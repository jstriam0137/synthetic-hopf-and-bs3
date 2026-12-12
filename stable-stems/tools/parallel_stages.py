"""Check two proof drivers after validating that every common import already has an interface."""
import os
from pathlib import Path
import re
import subprocess
import time

from sampling import memory, resources
from source_audit import code_only


def add_drivers(spec,work,paths):
    dest=work/"client"
    for name,deps in spec["drivers"].items():
        assert name not in paths and all(n in paths for n in deps)
        p=dest/(name+".agda")
        body="{-# OPTIONS --safe --cubical --guardedness #-}\nmodule "+name+" where\n"
        p.write_text(body+"".join("import "+s+"\n" for s in deps))
        paths[name]=p


def check_pair(names, first, agda, work, cfg, env, paths, seen, status, update, sha, check, nodes):
    # Agda's module graphs are checked again after compilation. The source walk is a
    # preflight guard against a change that would make the workers write the same interface.
    def unbuilt(n):
        used=set()
        todo=[n]
        while todo:
            x=todo.pop()
            if x in used or x in seen or x.startswith("Agda."):
                continue
            used.add(x)
            code=code_only(paths[x].read_text())
            for dep in re.findall(r'(?<![\w-])import\s+([^\s;(){}]+)',code):
                if dep in paths:
                    todo.append(dep)
        return used
    left,right=map(unbuilt,names)
    if left & right:
        raise ValueError(f"Unprepared common pole dependencies: {sorted(left & right)}")
    while memory()["MemAvailable"]//1024 < 10100:
        update("waiting for parallel-stage memory")
        time.sleep(10)
    status.update(stage=first,current=" and ".join(names))
    running={}
    checked=[]
    try:
        for i,n in enumerate(names,first):
            log=work/"logs"/f"{i:03d}-{n}.log"
            dot=log.with_suffix(".dot")
            cmd=[str(agda),"--safe","--guardedness","--profile=modules","--no-default-libraries",
                 "--library-file="+str(cfg/"libraries")]
            for d in ("client","source","cubical"):
                cmd.extend(["-i",str(work/d)])
            cmd.extend(["--dependency-graph="+str(dot),str(paths[n]),"+RTS","-N1","-M4100M","-F2","-A48M","-c","-s","-RTS"])
            row=dict(name=n,log=str(log),command=cmd,concurrent_with=names[1-(i-first)],peak_tree_rss_kib=0)
            status["attempts"].append(row)
            stream=log.open("wb")
            try:
                proc=subprocess.Popen(cmd,cwd=work,env=env,stdout=stream,stderr=subprocess.STDOUT)
            finally:
                stream.close()
            running[n]=(proc,row,time.monotonic(),log,dot)
        last=0
        while running:
            rss,sw=resources(os.getpid())
            status["peak_tree_rss_kib"]=max(status["peak_tree_rss_kib"],rss)
            status["peak_tree_swap_kib"]=max(status["peak_tree_swap_kib"],sw)
            mem=memory()
            status["peak_system_swap_used_kib"]=max(status["peak_system_swap_used_kib"],mem["SwapTotal"]-mem["SwapFree"])
            for n,(proc,row,start,log,dot) in list(running.items()):
                row["peak_tree_rss_kib"]=max(row["peak_tree_rss_kib"],resources(proc.pid)[0])
                pid,child,r=os.wait4(proc.pid,os.WNOHANG)
                if not pid:
                    continue
                proc.returncode=os.waitstatus_to_exitcode(child)
                del running[n]
                row.update(exit=proc.returncode,seconds=time.monotonic()-start,cpu_seconds=r.ru_utime+r.ru_stime,
                           log_sha256=sha(log))
                if proc.returncode:
                    raise RuntimeError(f"{n} failed with {proc.returncode}: {log}")
                names_in_graph=set(nodes.findall(dot.read_text()))
                assert n in names_in_graph and names_in_graph<=paths.keys()
                compiled=set()
                for module,path in check.findall(log.read_text(errors="replace")):
                    assert Path(path)==paths[module]
                    compiled.add(module)
                assert compiled <= (left if n==names[0] else right), (n,compiled-(left|right))
                checked.append(compiled)
                row.update(graph_nodes=len(names_in_graph),graph_sha256=sha(dot))
            if time.monotonic()-last > 15:
                status["compiled_manifest_modules"]=sum(1 for d in ("client","source","cubical")
                                                        for p in (work/d).rglob("*.agdai")
                                                        if p.stem not in status["build_drivers"])
                update("checking")
                last=time.monotonic()
            if running:
                time.sleep(0.75)
    finally:
        for proc, *_ in running.values():
            proc.terminate()
            proc.wait()
    assert len(checked)==2 and not checked[0]&checked[1]
    seen.update(*checked)
