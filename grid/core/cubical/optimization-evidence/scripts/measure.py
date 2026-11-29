"""Run the portable Agda acceptance build on fresh laptop sources and archive its measurements."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def write(path,value):
    tmp=path.with_suffix(".progress")
    tmp.write_text(json.dumps(value,indent=2)+"\n")
    tmp.replace(path)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("package",type=Path)
    cli.add_argument("evidence",type=Path)
    args=cli.parse_args()
    package=args.package.resolve(strict=True)
    dst=args.evidence.resolve()
    dst.mkdir(parents=True,exist_ok=False)
    native=package.parent/"measurements"
    native.mkdir(exist_ok=True)
    work=native/dst.name
    work.mkdir(exist_ok=False)
    if any(package.rglob('*.agdai')):
        raise ValueError("Refusing warm input")
    env={**os.environ,"TMPDIR":str(work),"PYTHONDONTWRITEBYTECODE":"1",
         "AGDA":"/home/user/octo-c151-20261120/agda/runtime/agda"}
    profile=json.loads((package/"manifest.json").read_text())["build"]["parallel"]
    meta=dict(status="running",start_utc=datetime.now(timezone.utc).isoformat(),
              source_run=str(work),source_package=str(package),source_manifest_sha256=sha(package/"manifest.json"),
              cpu_concurrency=profile["workers"],heap_per_worker_mib=8192,
              heap_note="Maximum per-worker heap. Batch-specific heap caps appear in compiler argv.",
              memory_reservation_budget_mib=profile.get("memory_budget_mib"),
              alloc_area_per_worker_mib=32,
              command=[sys.executable,"-u",str(package/"build.py")],staged_source_interfaces=0,
              disk_before_bytes=shutil.disk_usage(work).free,preflight_meminfo=Path("/proc/meminfo").read_text(),
              driver_pid=os.getpid(),scope="single continuous fresh laptop run through endpoints, clients and full validation")
    start=time.monotonic()
    with (dst/"driver.log").open("wb") as log:
        proc=subprocess.Popen(meta["command"],cwd=package,env=env,stdout=log,stderr=subprocess.STDOUT)
        meta["compiler_supervisor_pid"]=proc.pid
        write(dst/"state.json",meta)
        rc=proc.wait()
    elapsed=time.monotonic()-start
    found=list(work.glob("octo-source-agda-*/receipt.json"))
    meta.update(exit_code=rc,inclusive_seconds=elapsed,finished_utc=datetime.now(timezone.utc).isoformat())
    if len(found)==1:
        native_logs=found[0].parent
        for src in native_logs.iterdir():
            if src.is_file():
                shutil.copyfile(src,dst/src.name)
                if sha(dst/src.name)!=sha(src):
                    raise ValueError("Log hash mismatch "+src.name)
        rec=json.loads((dst/"receipt.json").read_text())
        fields=['graph_edges_match','sources_rehashed_after_validation','source_modules_checked_in_logs',
                'peak_sampled_aggregate_rss_kib','peak_sampled_process_swap_kib','seconds','system_seconds',
                'user_seconds','swap_before','swap_after','status','exit_code']
        meta["validation"]={k:rec[k] for k in fields if k in rec}
        meta["source_run"]=str(native_logs)
        meta["receipt_sha256"]=sha(dst/"receipt.json")
        checked=(rc==0 and rec["source_manifest_sha256"]==meta["source_manifest_sha256"] and
                 rec["graph_edges_match"] and rec["sources_rehashed_after_validation"] and
                 not rec['missing_fresh_source_checks'] and not rec['unexpected_nonbuiltin_modules'] and
                 rec['source_modules_checked_in_logs']==782)
        meta["status"]="passed" if checked and elapsed<7200 else "time target failed" if checked else "failed"
    else:
        meta["status"]="missing terminal receipt"
    write(dst/"state.json",meta)
    print(meta["status"],elapsed,flush=True)
    raise SystemExit(0 if meta["status"]=="passed" else 1)


if __name__=="__main__":
    main()
