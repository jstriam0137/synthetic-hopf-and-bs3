"""Replay the packaged BS³ client starting with source alone."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone

from source_audit import audit

HERE = Path(__file__).resolve().parent


def sha(p):
    with p.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False)+"\n")


def tree_usage(pid):
    rss = swap = 0
    pending = [pid]
    while pending:
        pid = pending.pop()
        proc = Path("/proc")/str(pid)
        try:
            status = (proc/"status").read_text()
            pending.extend(map(int,(proc/"task"/str(pid)/"children").read_text().split()))
        except (FileNotFoundError, ProcessLookupError):
            continue
        for row in status.splitlines():
            if row.startswith("VmRSS:"):
                rss += int(row.split()[1])
            elif row.startswith("VmSwap:"):
                swap += int(row.split()[1])
    return rss,swap


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runtime", type=Path, default=Path(os.environ.get("AGDA_RUNTIME","/home/user/octo-c151-20261120/agda/runtime")))
    parser.add_argument("--evidence", type=Path, default=HERE/"runs")
    args = parser.parse_args()
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    out = args.evidence/stamp
    out.mkdir(parents=True)
    spec = json.loads((HERE/"manifest.json").read_text())
    agda = args.runtime/"agda"
    if sha(agda) != spec["agda_sha256"]:
        raise ValueError("Agda binary differs from the pinned compiler")
    env = dict(os.environ)
    for k in ["AGDA_DIR","AGDA_DATA","AGDA_DATADIR","Agda_datadir"]:
        env.pop(k,None)
    env["XDG_DATA_HOME"] = str(args.runtime/"data")
    prim = Path(subprocess.check_output([agda,"--print-agda-data-dir"],env=env,text=True).strip())/"lib/prim"
    work = Path(tempfile.mkdtemp(prefix="closed-bs3-"))
    inputs = {}
    for n,v in spec["modules"].items():
        rel = n.replace(".","/")+".agda"
        if v["layer"] == "prim":
            src = prim/rel
        else:
            target = work/v["layer"]/rel
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(HERE/v["layer"]/rel,target)
            src = target
        if sha(src) != v["sha256"]:
            raise ValueError("Source hash differs for "+n)
        inputs[n] = src
    for cfg,h in spec["configs"].items():
        shutil.copyfile(HERE/cfg,work/cfg)
        if sha(work/cfg)!=h:
            raise ValueError(cfg)
    if list(work.rglob("*.agdai")):
        raise ValueError("Compiled interface in the initial source tree")
    receipt = dict(compiler=spec["agda_sha256"],source_manifest=sha(HERE/"manifest.json"),
                   driver_sha256=sha(Path(__file__)),audit_sha256=sha(HERE/"source_audit.py"),
                   version=subprocess.check_output([agda,"--version"],env=env,text=True),workspace=str(work),
                   installed_toolchain_seconds_included=0,initial_interfaces=0,concurrency=1,
                   measurement="sampled sum of supervisor and all descendants at 150 ms intervals",
                   aggregate_rss_kib=0,process_swap_kib=0,wsl_swap_kib=0,commands=[],passed=False)
    cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    roots = [work/n for n in ("project","cubical","client")]
    try:
        for name in spec["build_order"]:
            graph = out/(name+".dot")
            log = out/(name+".log")
            cmd = [str(agda),"--safe","--cubical","--guardedness","--no-default-libraries","--profile=modules"]
            for root in roots:
                cmd.extend(["-i",str(root)])
            cmd.extend(["--dependency-graph="+str(graph),str(inputs[name]),"+RTS","-N1","-M5120M","-A16M","-s","-RTS"])
            if name in spec.get("compacting_collector", []):
                cmd.insert(cmd.index("-s"), "-c")
            step = time.monotonic()
            peak = 0
            with log.open("wb") as f:
                process = subprocess.Popen(cmd,cwd=work,env=env,stdout=f,stderr=subprocess.STDOUT)
                while process.poll() is None:
                    rss,swap = tree_usage(os.getpid())
                    peak = max(peak,rss)
                    receipt["process_swap_kib"] = max(receipt["process_swap_kib"],swap)
                    mem = Path("/proc/meminfo").read_text()
                    used = int(re.search(r"SwapTotal:\s*(\d+)",mem)[1])-int(re.search(r"SwapFree:\s*(\d+)",mem)[1])
                    receipt["wsl_swap_kib"] = max(receipt["wsl_swap_kib"],used)
                    time.sleep(.15)
            receipt["aggregate_rss_kib"] = max(receipt["aggregate_rss_kib"],peak)
            receipt["commands"].append(dict(module=name,cmd=cmd,seconds=time.monotonic()-step,exit=process.returncode,
                                            aggregate_rss_kib=peak,log_sha256=sha(log)))
            save(out/"progress.json",receipt["commands"])
            if process.returncode:
                raise ValueError(log.read_text(errors="replace")[-1500:])
        closure = {n for p in out.glob("*.dot") for n in re.findall(r'label="([^"]+)"',p.read_text())}
        if closure != set(inputs):
            raise ValueError(("closure difference",sorted(closure^set(inputs))))
        if any(sha(p)!=spec["modules"][n]["sha256"] for n,p in inputs.items()):
            raise ValueError("Source changed during replay")
        facts = audit(inputs,work,prim)
        save(out/"foundations.json",facts)
        if facts["violations"]:
            raise ValueError(facts["violations"])
        receipt["passed"] = True
    finally:
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        receipt.update(elapsed=time.monotonic()-start,user_cpu=after.ru_utime-cpu.ru_utime,
                       system_cpu=after.ru_stime-cpu.ru_stime,interface_bytes=sum(p.stat().st_size for p in work.rglob("*.agdai")))
        save(out/"receipt.json",receipt)
        print(out,receipt["passed"],receipt["elapsed"],flush=True)


if __name__ == "__main__":
    main()
