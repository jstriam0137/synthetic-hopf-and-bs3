"""Replay a source-only Agda package on Linux. All compiler output goes in a new directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import shutil
import subprocess
import tempfile
import time
import traceback
import zipfile

from sampling import memory, resources, save
from source_audit import audit
from parallel_stages import add_drivers, check_pair

COMPILER = "bc92eacf772bb0a937aff5650c5ce0d12bd1c603716fb129be157e4f0e9c1b49"
CHECK = re.compile(r"^\s*(?:\(\s*\d+/\s*\d+\)\s*)?Checking (\S+) \((.+?)\)\.", re.M)
NODES = re.compile(r'm\d+\[label="([^"]+)"\]')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(package, runtime, output, mirror=None):
    start = time.monotonic()
    output.mkdir(parents=True, exist_ok=False)
    if mirror:
        mirror.mkdir(parents=True, exist_ok=True)
    status = dict(status="preparing", run=str(output), pid=os.getpid(), start_unix=time.time(),
                  build_script=sha(Path(__file__)), initial_memory_kib=memory(), kernel=platform.release(),
                  concurrency=1, attempts=[], peak_tree_rss_kib=0, peak_tree_swap_kib=0,
                  peak_system_swap_used_kib=0)

    def update(phase):
        mem=memory()
        status["min_system_available_kib"]=min(status.get("min_system_available_kib",mem["MemAvailable"]),mem["MemAvailable"])
        agda_rss=0
        count=0
        for path in Path("/proc").glob("[0-9]*/comm"):
            try:
                if path.read_text().strip()=="agda":
                    count+=1
                    agda_rss+=next((int(s.split()[1]) for s in (path.parent/"status").read_text().splitlines()
                                    if s.startswith("VmRSS:")),0)
            except (FileNotFoundError,ProcessLookupError):
                continue
        status["max_system_agda_count"]=max(status.get("max_system_agda_count",0),count)
        status["peak_system_agda_rss_kib"]=max(status.get("peak_system_agda_rss_kib",0),agda_rss)
        status.update(status=phase, elapsed_seconds=round(time.monotonic()-start, 3))
        save(output/"status.json", status)
        if mirror:
            save(mirror/"status.json", status)

    update("preparing")
    try:
        agda = runtime/"agda"
        assert sha(agda) == COMPILER
        status.update(compiler_sha256=COMPILER, version=subprocess.check_output([agda, "--version"], text=True).strip(),
                      package_sha256=sha(package))
        with zipfile.ZipFile(package) as z:
            assert len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None
            manifest = json.loads(z.read("sources.json"))
            plan = json.loads(z.read("plan.json"))
            assert {v["path"] for v in manifest.values()} == {n for n in z.namelist() if n.endswith(".agda")}
            paths = {}
            for name, info in manifest.items():
                rel = Path(info["path"])
                assert rel.parts[0] in ("source","cubical","client")
                assert rel.parts[1:] == Path(*name.split(".")).with_suffix(".agda").parts
                p = output/rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(z.read(info["path"]))
                assert sha(p) == info["sha256"]
                paths[name] = p
            lib = output/"cubical/cubical.agda-lib"
            lib.write_bytes(z.read("cubical/cubical.agda-lib"))
            assert lib.read_text().split("flags:")[1].split() == [
                "--safe","--cubical","--no-import-sorts","-WnoUnsupportedIndexedMatch","--guardedness"]
            status.update(manifest_modules=len(manifest), stages=plan["stages"], external_clients=plan["clients"])
        cfg = output/"config"
        cfg.mkdir()
        (cfg/"libraries").write_text(str(lib)+"\n")
        shutil.copytree(runtime/"data",output/"data",ignore=shutil.ignore_patterns("*.agdai","_build"))
        env = dict(os.environ, XDG_DATA_HOME=str(output/"data"), AGDA_DIR=str(cfg))
        for key in ("Agda_datadir","AGDA_DATA","AGDA_DATADIR"):
            env.pop(key,None)
        data = Path(subprocess.check_output([agda,"--print-agda-data-dir"],env=env,text=True).strip())
        assert data.is_relative_to(output/"data") and not any(output.rglob("*.agdai"))
        prim = data/"lib/prim"
        assert prim.is_dir()
        for p in prim.rglob("*.agda"):
            paths[".".join(p.relative_to(prim).with_suffix("").parts)] = p
        spec=plan.get("pole_split")
        status["build_drivers"]={}
        if spec:
            add_drivers(spec,output,paths)
            status.update(concurrency=2,build_drivers={n:sha(paths[n]) for n in spec["drivers"]})
        status.update(initial_interfaces=0, primitive_hashes={n:sha(p) for n,p in paths.items() if prim in p.parents})
        logs = output/"logs"
        logs.mkdir()
        seen = set()
        clients = set()
        for i,name in enumerate(plan["stages"],1):
            if spec and name==spec["parallel"][0]:
                check_pair(spec["parallel"],i,agda,output,cfg,env,paths,seen,status,update,sha,CHECK,NODES)
                continue
            if spec and name==spec["parallel"][1]:
                continue
            heap = plan.get("heaps",{}).get(name,plan.get("default_heap",8500))
            log = logs/f"{i:03d}-{name}.log"
            graph = log.with_suffix(".dot")
            cmd = [str(agda),"--safe","--guardedness","--profile=modules","--no-default-libraries",
                   "--library-file="+str(cfg/"libraries")]
            for d in ("client","source","cubical"):
                if (output/d).is_dir():
                    cmd += ["-i",str(output/d)]
            gc = plan.get("gc_options",{}).get(name,["-F1.25","-A8M"])
            assert gc in (["-F1.25","-A8M"],["-F2","-A48M"])
            cmd += ["--dependency-graph="+str(graph),str(paths[name]),"+RTS","-N1",*gc,
                    "-c","-M"+str(heap)+"M","-s","-RTS"]
            row = dict(name=name,command=cmd,log=str(log),peak_tree_rss_kib=0)
            status["attempts"].append(row)
            status.update(stage=i,current=name)
            update("checking")
            since = time.monotonic()
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            with log.open("wb") as stream:
                proc = subprocess.Popen(cmd,cwd=output,env=env,stdout=stream,stderr=subprocess.STDOUT)
                next_update = 0
                while proc.poll() is None:
                    rss,sw = resources(os.getpid())
                    row["peak_tree_rss_kib"] = max(row["peak_tree_rss_kib"],rss)
                    status["peak_tree_rss_kib"] = max(status["peak_tree_rss_kib"],rss)
                    status["peak_tree_swap_kib"] = max(status["peak_tree_swap_kib"],sw)
                    mem = memory()
                    status["peak_system_swap_used_kib"] = max(status["peak_system_swap_used_kib"],mem["SwapTotal"]-mem["SwapFree"])
                    if time.monotonic() >= next_update:
                        status["compiled_manifest_modules"] = sum(1 for d in ("source","cubical","client")
                            for p in (output/d).rglob("*.agdai") if p.stem not in status["build_drivers"])
                        update("checking")
                        next_update = time.monotonic()+15
                    try:
                        proc.wait(timeout=1)
                    except subprocess.TimeoutExpired:
                        pass
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            row.update(exit=proc.returncode,seconds=time.monotonic()-since,log_sha256=sha(log),
                       cpu_seconds=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime)
            if proc.returncode:
                raise RuntimeError(f"{name} exited {proc.returncode}: {log}")
            for n,p in CHECK.findall(log.read_text(errors="replace")):
                assert Path(p) == paths[n],(n,p)
                seen.add(n)
            nodes = set(NODES.findall(graph.read_text()))
            assert name in nodes and nodes <= paths.keys()
            row.update(graph_nodes=len(nodes), graph_sha256=sha(graph))
            if name in plan["clients"]:
                clients.update(nodes)
        update("auditing")
        assert set(manifest) == {n for n in clients if n in manifest}, sorted(set(manifest)-clients)[:20]
        assert clients-seen <= {"Agda.Primitive","Agda.Primitive.Cubical"}, sorted(clients-seen)[:20]
        for n,info in manifest.items():
            assert sha(paths[n]) == info["sha256"]
        report = audit({n:paths[n] for n in clients|set(status["build_drivers"])},output,prim)
        save(output/"foundations.json",report)
        assert not report["violations"],report["violations"][:5]
        if mirror:
            shutil.copyfile(output/"foundations.json",mirror/"foundations.json")
        status.update(compiled_manifest_modules=len(manifest),audit_sha256=sha(output/"foundations.json"),
                      cpu_seconds=sum(r["cpu_seconds"] for r in status["attempts"]),
                      host_end=memory())
        update("verified")
    except BaseException:
        status["error"] = traceback.format_exc()
        update("failed")
        raise


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("package", type=Path)
    p.add_argument("--runtime", required=True, type=Path, help="directory containing agda and data/")
    p.add_argument("--output", type=Path, help="new directory on a native Linux filesystem")
    p.add_argument("--mirror", type=Path, help="optional directory for live status and foundations report")
    a = p.parse_args()
    out = a.output or Path(tempfile.mkdtemp(prefix="stable-stems-"))/"replay"
    print(out.resolve(), flush=True)
    run(a.package.resolve(),a.runtime.resolve(),out.resolve(),a.mirror.resolve() if a.mirror else None)
