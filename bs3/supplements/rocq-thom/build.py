"""Run both stock recursive checks from the frozen sources on one clock."""
import argparse
from datetime import datetime, timezone
import io
import os
from pathlib import Path, PurePosixPath
import platform
import resource
import subprocess
import sys
import tempfile
import threading
import time
from zipfile import ZipFile

from replay import CORE, HERE, SUPPLEMENT, load, save, sha


def package(core, dest):
    if sha(core) != CORE or sha(HERE/"sources.zip") != SUPPLEMENT:
        raise ValueError("release archive hash mismatch")
    def inspect(z):
        for entry in z.infolist():
            p = PurePosixPath(entry.filename)
            if p.is_absolute() or ".." in p.parts or p.suffix.lower() in {".vo",".vos",".vok",".vio",".agdai",".cmi",".cmx",".cmxs"}:
                raise ValueError(f"unexpected archived file: {p}")
    with ZipFile(HERE/"sources.zip") as supplements:
        inspect(supplements)
    with ZipFile(core) as archive:
        inspect(archive)
        with ZipFile(io.BytesIO(archive.read("reference-sources.zip"))) as reference:
            inspect(reference)
        archive.extractall(dest)


def switch_bin(name):
    switch = name or os.environ.get("OPAMSWITCH") or subprocess.check_output(["opam","switch","show"],text=True).strip()
    if not switch:
        raise ValueError("select the installed pinned opam switch with --switch")
    bindir = Path(subprocess.check_output(["opam","var","bin","--switch="+switch],text=True).strip())
    return switch, bindir/"rocq"


def sample_tree():
    waiting, visited = [os.getpid()], set()
    rss = swap = 0
    while waiting:
        pid = waiting.pop()
        if pid in visited:
            continue
        visited.add(pid)
        proc = Path("/proc")/str(pid)
        try:
            for task in (proc/"task").iterdir():
                waiting.extend(map(int,(task/"children").read_text().split()))
            for line in (proc/"status").read_text().splitlines():
                if line.startswith("VmRSS:"):
                    rss += int(line.split()[1])
                if line.startswith("VmSwap:"):
                    swap += int(line.split()[1])
        except (FileNotFoundError, ProcessLookupError):
            pass
    return rss, swap


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("core_zip",type=Path)
    p.add_argument("new_run",type=Path)
    p.add_argument("--switch",help="installed pinned opam switch; defaults to the active switch")
    p.add_argument("--preflight",action="store_true",help="verify source archives and compiler pins without running the build")
    args = p.parse_args()
    core = args.core_zip.resolve(strict=True)
    root = args.new_run.resolve()
    if root.exists():
        raise FileExistsError("choose a new output directory")
    switch, rocq = switch_bin(args.switch)
    if args.preflight:
        with tempfile.TemporaryDirectory(prefix="bs3-joint-preflight-") as td:
            pkg = Path(td)/"package"
            package(core,pkg)
            subprocess.run([sys.executable,"-B",str(pkg/"verify_inputs.py"),"--compiler",str(rocq),str(pkg)],check=True)
        print("Source archives and toolchain pins verified. No proof compilation or kernel check was run.")
        return
    root.mkdir(parents=True)
    pkg = root/"package"
    cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
    driver_cpu = resource.getrusage(resource.RUSAGE_SELF)
    clock = time.monotonic()
    boot_clock = time.clock_gettime(time.CLOCK_BOOTTIME)
    records = dict(scope="continuous source-only core and downstream compilation plus both full recursive checks",
                   started_utc=datetime.now(timezone.utc).isoformat(), toolchain_installation_included=False,
                   boot_id=Path("/proc/sys/kernel/random/boot_id").read_text().strip(),
                   host=platform.node(), platform=platform.platform(), cpu_affinity=sorted(os.sched_getaffinity(0)),
                   core_archive_sha256=CORE,supplement_archive_sha256=SUPPLEMENT,
                   drivers={n:sha(HERE/n) for n in ("build.py","replay.py")},opam_switch=switch,
                   memory_start=Path("/proc/meminfo").read_text(),rss_sample_interval_seconds=.25,commands=[])
    done = threading.Event()
    peak = [0,0]
    def monitor():
        with (root/"aggregate-resources.csv").open("w") as f:
            f.write("elapsed_seconds,process_tree_rss_kib,process_tree_swap_kib\n")
            while not done.is_set():
                rss, swap = sample_tree()
                peak[:] = max(peak[0],rss), max(peak[1],swap)
                f.write(f"{time.monotonic()-clock:.3f},{rss},{swap}\n")
                f.flush()
                done.wait(.25)
    sampler = threading.Thread(target=monitor,daemon=True)
    sampler.start()
    env = dict(os.environ,OPAMSWITCH=switch,PYTHONDONTWRITEBYTECODE="1")
    for n in ("ROCQPATH","COQPATH","COQLIB","ROCQ_LIB","ROCQLIB","OCAMLRUNPARAM"):
        env.pop(n,None)
    try:
        package(core,pkg)
        commands = [
            ("core",["bash",str(pkg/"build.sh"),str(root/"replay")]),
            ("supplements",[sys.executable,"-B",str(HERE/"replay.py"),"--job",str(root),
                            "--core-zip",str(core),"--result",str(root/"downstream"),"--rocq",str(rocq),
                            "--publish",str(root/"supplement-evidence")])]
        for label, command in commands:
            with (root/(label+".log")).open("wb") as out:
                argv=["opam","exec","--switch="+switch,"--",*command]
                records["commands"].append(argv)
                save(root/"state.json",dict(status=label,elapsed_seconds=time.monotonic()-clock))
                subprocess.run(argv,env=env,cwd=root,stdout=out,stderr=subprocess.STDOUT,check=True)
        core_receipt = load(root/"replay/complete-replay.json")
        joint = load(root/"supplement-evidence/receipt.json")
        if (core_receipt["exit"] or joint["core_archive_sha256"]!=CORE or joint["supplement_archive_sha256"]!=SUPPLEMENT or
                joint["core_validation_sha256"]!=sha(root/"replay/complete-replay.json") or joint["compiled"]!=38):
            raise ValueError("stage receipts differ from the integrated scope")
        if records["drivers"] != {n:sha(HERE/n) for n in records["drivers"]}:
            raise ValueError("driver sources changed during replay")
        records.update(status="passed",core_receipt_sha256=sha(root/"replay/complete-replay.json"),
                       supplementary_receipt_sha256=sha(root/"supplement-evidence/receipt.json"),
                       core_modules=len(load(root/"replay/build/receipt.json")["checked_objects"]),
                       supplementary_modules=joint["compiled"],recursive_union_modules=joint["checked"])
    except Exception as e:
        records.update(status="failed",error=repr(e))
        raise
    finally:
        done.set()
        sampler.join()
        end_cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
        end_driver_cpu = resource.getrusage(resource.RUSAGE_SELF)
        secs = time.monotonic()-clock
        boot_secs = time.clock_gettime(time.CLOCK_BOOTTIME)-boot_clock
        records.update(monotonic_seconds=secs,boottime_seconds=boot_secs,
                       within_two_hours=records.get("status")=="passed" and max(secs,boot_secs)<7200,
                       children_user_seconds=end_cpu.ru_utime-cpu.ru_utime,
                       children_system_seconds=end_cpu.ru_stime-cpu.ru_stime,
                       total_user_seconds=end_cpu.ru_utime-cpu.ru_utime+end_driver_cpu.ru_utime-driver_cpu.ru_utime,
                       total_system_seconds=end_cpu.ru_stime-cpu.ru_stime+end_driver_cpu.ru_stime-driver_cpu.ru_stime,
                       peak_sampled_aggregate_rss_kib=peak[0],peak_sampled_aggregate_swap_kib=peak[1],
                       memory_end=Path("/proc/meminfo").read_text())
        save(root/"integrated-receipt.json",records)
        save(root/"state.json",dict(status=records["status"],elapsed_seconds=secs,
                                    within_two_hours=records["within_two_hours"]))


if __name__ == "__main__":
    main()
