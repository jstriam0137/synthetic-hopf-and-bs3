"""Check the finite lower projective towers and their colimits as ordinary HoTT."""
import argparse
from hashlib import sha256
import io
import json
import os
import importlib.util
from pathlib import Path
import re
import resource
import shutil
import subprocess
import tempfile
import time
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
BASE=HERE.parents[2]
ARCHIVE=BASE/"rank-one-unitary/rocq/rank-one-rocq-sources-334052ec31f25998.zip"
PIN="b7d2b5739b80416e6c14ff463372f6c7c53dd4f572f844bf263d87bbf6e08cd0"
PINS={"rocq":"c31c6cab59e5ced247e8d4846bfc6425a47f639f22b1562d5ed257acfb9b4c7d",
      "rocqchk":"f61e2493add610b4669fc8eac7cdd1bddd41016ddc44030fa0ef04968eccb855",
      "rocqworker":"e5461bba79fdde1327c4e1b978db77c7f0930af503c1432b580ee096433c4a45"}
h=lambda b:sha256(b).hexdigest()


def main(a):
    standalone=(HERE/"manifest.json").exists() and (HERE/"sources").is_dir()
    if not standalone:assert h(ARCHIVE.read_bytes())==PIN
    first=a.recheck is None
    root=Path(tempfile.mkdtemp(prefix="tower-doubling-")) if first else a.recheck.resolve()
    logs=HERE/"evidence"/root.name
    logs.mkdir(parents=True,exist_ok=True)
    print(root,flush=True)
    rocq=Path(shutil.which("rocq")).resolve()
    for x in [rocq,rocq.with_name("rocqchk"),rocq.parents[1]/"lib/rocq-runtime/rocqworker"]:
        assert h(x.read_bytes())==PINS[x.name]
    prefix="rank-one-unitary/rocq/"
    inputs={}
    audits={}
    helpers=["bar/closure_audit.py","singular/source_audit.py"]
    if standalone:
        spec=json.loads((HERE/"manifest.json").read_text())
        assert spec["compilers"]==PINS and spec["source_archive"]==PIN
        assert set(spec["sources"])=={p.relative_to(HERE/"sources").as_posix()
                                      for p in (HERE/"sources").rglob("*") if p.is_file()}
        for k,v in spec["sources"].items():
            inputs[k]=(HERE/"sources"/k).read_bytes()
            assert h(inputs[k])==v
        for k in helpers:
            audits[k]=(HERE/"tools"/k).read_bytes()
            assert h(audits[k])==spec["audit_tools"][k]
    else:
        with ZipFile(ARCHIVE) as z:
            old=ZipFile(io.BytesIO(z.read("checkpoint059/rocq/bs3/sources.zip")))
            extra=ZipFile(io.BytesIO(z.read(prefix+"singular/Coq-HoTT-sources.zip")))
            for k in old.namelist():
                if k.startswith("hott/") and k.endswith(".v") or k=="local/QuaternionicProjectiveSpace.v":
                    inputs[k]=old.read(k)
            for k in extra.namelist():
                if k.startswith("hott/") and k.endswith(".v"):
                    if k in inputs:
                        assert inputs[k]==extra.read(k)
                    inputs[k]=extra.read(k)
            refs=json.loads(z.read("verified-sources.json"))
            for k,v in refs.items():
                if k.startswith("local/"):
                    if k in old.namelist():inputs[k]=old.read(k)
                    else:
                        folder="clutch" if k.endswith("SignedHopfLine.v") else "torsor"
                        inputs[k]=z.read(prefix+folder+"/"+Path(k).name)
                    assert h(inputs[k])==v
            for k in helpers:
                audits[k]=z.read(prefix+k)
        for x in HERE.glob("*.v"):
            inputs["supplement/"+x.name]=x.read_bytes()
    for k,v in audits.items():
        p=root/"tools"/k
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(v)
    for k,v in inputs.items():
        p=root/k
        p.parent.mkdir(parents=True,exist_ok=True)
        if not first and p.exists() and not k.startswith("supplement/"):
            assert p.read_bytes()==v
        else:
            p.write_bytes(v)
    flags=["-R","hott","HoTT","-Q","local","","-Q","cd","LowerCD","-Q","supplement","Lower"]
    env={k:v for k,v in os.environ.items() if k not in ("COQLIB","COQPATH","ROCQPATH","ROCQ_LIB")}
    events=[];peak=swap=0
    t0=time.monotonic()
    def check(argv,tag):
        nonlocal peak,swap
        p=logs/(tag+".log")
        with p.open("wb") as out:
            started=time.monotonic()
            proc=subprocess.Popen([str(rocq),*argv],cwd=root,stdout=out,stderr=subprocess.STDOUT,env=env)
            while proc.poll() is None:
                stack=[os.getpid()];rss=sw=0
                while stack:
                    pid=stack.pop();status=Path("/proc",str(pid))
                    try:
                        stack.extend(map(int,(status/"task"/str(pid)/"children").read_text().split()))
                        mem=(status/"status").read_text()
                    except (FileNotFoundError,ProcessLookupError):
                        continue
                    for match in re.finditer(r"^(VmRSS|VmSwap):\s*(\d+)",mem,re.M):
                        if match[1]=="VmRSS":rss+=int(match[2])
                        else:sw+=int(match[2])
                peak=max(peak,rss);swap=max(swap,sw)
                time.sleep(.08)
        events.append(dict(argv=[str(rocq),*argv],seconds=time.monotonic()-started,
                           exit=proc.returncode,log=p.name,log_sha256=h(p.read_bytes())))
        if proc.returncode:
            raise RuntimeError(p.read_text()[-2100:])
        return p.read_text()
    closed={}
    status="failed"
    try:
        initially=len(list(root.rglob("*.vo")))
        if first:assert initially==0
        check(["--version"],"compiler-version")
        data=check(["dep",*flags,*sorted(inputs)],"dependencies")
        graph={}
        for line in data.splitlines():
            left,_,right=line.partition(":")
            for q in left.split():
                if q.endswith(".vo"):
                    graph[q]=[v for v in right.split() if v.endswith(".vo")]
        obj="supplement/TowerCayleyClient.vo"
        def visit(node):
            if node not in closed:
                for dep in graph[node]:visit(dep)
                closed[node]=True
        visit(obj)
        for obj in closed:
            src=str(Path(obj).with_suffix(".v"))
            if first or src.startswith("supplement/") or not (root/obj).is_file():
                check(["compile","-q","-noinit","-indices-matter","-disallow-sprop",*flags,src],src.replace("/","_"))
        kernel=check(["check","-indices-matter","-bytecode-compiler","yes","-o",*flags,"Lower.TowerCayleyClient"],"kernel")
        got={str(Path(n).relative_to(root)) if Path(n).is_absolute() else n
             for n in re.findall(r"^\[intern (.+?) \.\.\.",kernel,re.M)}
        assert got==set(closed),(got-set(closed),set(closed)-got)
        for phrase in ["Modules were successfully checked","Set is predicative",
                       "Constants/Inductives relying on type-in-type: <none>",
                       "Constants/Inductives relying on unsafe (co)fixpoints: <none>",
                       "Inductives whose positivity is assumed: <none>"]:assert phrase in kernel
        assert all(h((root/Path(k).with_suffix(".v")).read_bytes())==h(inputs[str(Path(k).with_suffix(".v"))])
                   for k in closed)
        if standalone:assert set(spec["sources"])=={str(Path(k).with_suffix(".v")) for k in closed}
        module=importlib.util.spec_from_file_location("closure_audit",root/"tools/bar/closure_audit.py")
        audit=importlib.util.module_from_spec(module)
        module.loader.exec_module(audit)
        audit.audit(root,logs,{str(Path(k).with_suffix(".v")) for k in closed})
        status="passed"
    finally:
        u=resource.getrusage(resource.RUSAGE_CHILDREN)
        (logs/"receipt.json").write_text(json.dumps(dict(status=status,source_archive=PIN,compilers=PINS,
          native=str(root),original_objects=initially,clean=first,standalone_package=standalone,
          source_driver_sha256=h(Path(__file__).read_bytes()), commands=events,elapsed_seconds=time.monotonic()-t0,
          child_user_seconds=u.ru_utime,child_system_seconds=u.ru_stime,peak_sampled_tree_rss_kib=peak,
          peak_sampled_tree_swap_kib=swap,concurrency=1,
          closure={str(Path(k).with_suffix(".v")):h(inputs[str(Path(k).with_suffix(".v"))]) for k in closed}),indent=2))
    print(status,len(closed),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--recheck",type=Path,help="development retry in the specified private source tree")
    main(ap.parse_args())

