"""Build and audit the finite Hopf endpoints selected by the source manifest."""
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from agda_result import timed_result

root = Path(__file__).resolve().parent
manifest = json.loads((root / "manifest.json").read_text())
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
exe = os.environ.get("AGDA") or shutil.which("agda")
if not exe or sha(Path(exe)) != manifest["compiler_sha256"]:
    sys.exit("Set AGDA to the pinned Agda 2.9.0-rc3 binary (see README).")
primitives = Path(subprocess.check_output([str(exe), "--print-agda-data-dir"], text=True).strip()) / "lib/prim"
for name, digest in manifest["builtin_files"].items():
    if sha(primitives / name) != digest:
        sys.exit("Builtin source hash mismatch: " + name)
if any(root.rglob("*.agdai")):
    sys.exit("The extracted source directory contains Agda interfaces.")
for name, digest in manifest["files"].items():
    if sha(root / name) != digest:
        sys.exit("Source hash mismatch: " + name)
run = Path(tempfile.mkdtemp(prefix="octo-source-agda-")).resolve()
for directory in ["src", "client", "dependencies"]:
    shutil.copytree(root / directory, run / directory)
libfile = run / "libraries"
libfile.write_text(str(run / "dependencies/cubical/cubical.agda-lib") + "\n")
common = [str(exe), "--safe", "--guardedness", "--no-default-libraries",
          "--library-file=" + str(libfile), "--library=cubical-0.9",
          "-i", str(run/"src"), "-i", str(run/"dependencies/cubical")]
common_rts = ["+RTS", "-M8192M", "-N1", "-A32M", "-s", "-RTS"]
profile = manifest.get("build", {"scope": "real finite-factory checkpoint only",
    "endpoints": ["src/C152Real/RealFactory.agda"], "client": "client/C152Real/Client.agda",
    "clients": ["client/C152Real/Client.agda"]})
audit = {"scope": profile["scope"], "host":platform.platform(),
         "compiler_sha256":sha(Path(exe)), "source_manifest_sha256":sha(root/"manifest.json"),
         "run":str(run), "concurrency":1, "commands":[], "samples":0}
audit["version"] = subprocess.check_output([exe, "--version"], text=True).strip()
audit["memory_before"] = Path("/proc/meminfo").read_text()
audit["disk_before_bytes"] = shutil.disk_usage(run).free
audit["sampling_interval_seconds"] = 0.20
print("Persistent output and full logs:", run, flush=True)
cpu0 = resource.getrusage(resource.RUSAGE_CHILDREN)
driver_cpu0 = resource.getrusage(resource.RUSAGE_SELF)
def snapshot():
    processes = {}
    for item in Path("/proc").iterdir():
        if not item.name.isdigit():
            continue
        try:
            vals = {}
            for line in (item/"status").read_text().splitlines():
                if line.startswith(("PPid:", "VmRSS:", "VmSwap:")):
                    key, val = line.split(":", 1)
                    vals[key] = int(val.split()[0])
            processes[int(item.name)] = vals
        except (FileNotFoundError, PermissionError, ProcessLookupError):
            pass
    tree = {os.getpid()}
    while True:
        expanded = tree | {pid for pid, data in processes.items() if data.get("PPid") in tree}
        if expanded == tree:
            break
        tree = expanded
    return [sum(processes.get(pid, {}).get(key, 0) for pid in tree) for key in ("VmRSS", "VmSwap")]
audit["peak_sampled_aggregate_rss_kib"] = audit["peak_sampled_process_swap_kib"] = 0
def swap_counters():
    return {k:int(v) for k,v in (line.split() for line in Path("/proc/vmstat").read_text().splitlines())
            if k in ("pswpin","pswpout")}
audit["swap_before"] = swap_counters()
def sample():
    rss, swap = snapshot()
    audit["samples"] += 1
    audit["peak_sampled_aggregate_rss_kib"] = max(rss, audit["peak_sampled_aggregate_rss_kib"])
    audit["peak_sampled_process_swap_kib"] = max(swap, audit["peak_sampled_process_swap_kib"])
    measurements.write(f"{time.monotonic()-start:.3f},{rss},{swap}\n")

jobs = [(Path(p).stem, [str(run/p)]) for p in profile["endpoints"]]
jobs.append(("external-client", ["-i",str(run/"client"),"--dependency-graph="+str(run/"imports.dot"),
                                  str(run/profile["client"])]))
start = time.monotonic()
measurements = (run/"resources.csv").open("w", buffering=1)
measurements.write("seconds,aggregate_process_rss_kib,aggregate_process_swap_kib\n")
code = 0
if "parallel" in profile:
    from agda_parallel import precompile
    code = precompile(run, root, profile["parallel"], common, common_rts, sample, audit)
for name, args in jobs:
    if code:
        break
    cmd = common + args + common_rts
    with (run / (name+".log")).open("w") as log:
        t = time.monotonic()
        with subprocess.Popen(cmd, cwd=run, stdout=log, stderr=subprocess.STDOUT) as proc:
            while proc.poll() is None:
                sample()
                time.sleep(0.20)
            code = proc.returncode
    audit["commands"].append({"argv":cmd,"code":code,"seconds":time.monotonic()-t})
    if code:
        break
if code == 0:
    labels = set(re.findall(r'label\s*=\s*"([^"]+)"', (run/"imports.dot").read_text()))
    expected = set(json.loads((root/"evidence/inventory.json").read_text())["modules"])
    audit["graph_missing"] = sorted(expected-labels)
    audit["graph_extra"] = sorted(labels-expected)
    if labels != expected:
        code = 1
    from agda_audit import audit_sources
    inventory = json.loads((root/"evidence/inventory.json").read_text())["modules"]
    actual_checks = set()
    check_log_hashes = {}
    for log in sorted(run.glob("*.log")):
        check_log_hashes[log.name] = sha(log)
        actual_checks.update(re.findall(r"^\s*Checking ([^\s]+) \(",log.read_text(),re.M))
    expected_checks = {name for name, item in inventory.items() if item["layer"] != "compiler"}
    audit["compiler_logs_sha256"] = check_log_hashes
    audit["source_modules_checked_in_logs"] = len(actual_checks & expected_checks)
    audit["missing_fresh_source_checks"] = sorted(expected_checks - actual_checks)
    if audit["missing_fresh_source_checks"]:
        code = 1
    audit["unexpected_nonbuiltin_modules"] = audit_sources(run,inventory,primitives,run/"fresh-source-audit.json")
    if audit["unexpected_nonbuiltin_modules"]:
        code = 1
    if "parallel" in profile:
        from agda_parallel import graph_edges
        actual_graph = graph_edges((run/"imports.dot").read_text())
        recorded_graph = graph_edges((root/"evidence/compiler-graph.dot").read_text())
        audit["graph_edges_match"] = actual_graph == recorded_graph
        audit["graph_edges"] = sum(map(len, actual_graph.values()))
        if not audit["graph_edges_match"]:
            code = 1
    variants = [(run/p).with_suffix(".agdai") for p in profile["endpoints"] + profile["clients"]]
    if not all(p.is_file() for p in variants):
        code = 1
    for filename, digest in manifest["files"].items():
        if filename.endswith(".agda") and sha(run/filename) != digest:
            raise RuntimeError("Compiled source differs from package: " + filename)
    audit["sources_rehashed_after_validation"] = True
    sample()
cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
driver_cpu = resource.getrusage(resource.RUSAGE_SELF)
audit.update(seconds=time.monotonic()-start, user_seconds=cpu.ru_utime-cpu0.ru_utime,
             driver_user_seconds=driver_cpu.ru_utime-driver_cpu0.ru_utime,
             driver_system_seconds=driver_cpu.ru_stime-driver_cpu0.ru_stime,
             swap_after=swap_counters(),
             system_seconds=cpu.ru_stime-cpu0.ru_stime,
             graph_sha256=sha(run/"imports.dot") if (run/"imports.dot").exists() else None)
audit.update(timed_result(code, audit["seconds"]))
measurements.close()
(run/"receipt.json").write_text(json.dumps(audit, indent=2)+"\n")
print(json.dumps(audit, indent=2))
raise SystemExit(audit["exit_code"])
