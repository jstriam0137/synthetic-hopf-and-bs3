"""Cold Agda replay with disjoint module sets, resource accounting and a final client audit."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import traceback
import zipfile

from build import CHECK, COMPILER, NODES, sha
from parallel_stages import add_drivers
from sampling import memory, resources, save
from schedule import closures, schedule
from source_audit import audit


def prepare(package, runtime, work):
    agda = runtime / "agda"
    assert sha(agda) == COMPILER
    paths = {}
    with zipfile.ZipFile(package) as z:
        assert len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None
        for tool in ("fast.py", "build.py", "parallel_stages.py", "source_audit.py", "sampling.py", "schedule.py"):
            assert z.read("tools/" + tool) == Path(__file__).with_name(tool).read_bytes()
        manifest = json.loads(z.read("sources.json"))
        tasks = json.loads(z.read("parallel.json"))
        assert {k for k in z.namelist() if k.endswith(".agda")} == {v["path"] for v in manifest.values()}
        for n, info in manifest.items():
            rel = Path(info["path"])
            assert rel.parts[0] in ("source", "client", "cubical")
            assert rel.parts[1:] == Path(*n.split(".")).with_suffix(".agda").parts
            paths[n] = p = work / rel
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(z.read(info["path"]))
            assert sha(p) == info["sha256"]
        lib = work / "cubical/cubical.agda-lib"
        lib.write_bytes(z.read("cubical/cubical.agda-lib"))
        assert lib.read_text().split("flags:")[1].split() == [
            "--safe", "--cubical", "--no-import-sorts", "-WnoUnsupportedIndexedMatch", "--guardedness"]
        plan = json.loads(z.read("plan.json"))
        clients = [c for driver in plan["clients"] for c in plan["pole_split"]["drivers"][driver]]
    cl = closures({n: p.read_bytes() for n, p in paths.items()})
    assert tasks == schedule(cl, clients)
    owner = {}
    for key, task in tasks.items():
        area = set().union(*(cl[n] for n in task["imports"]))
        assert {owner[n] for n in area & owner.keys()} == set(task["needs"])
        fresh = area - owner.keys()
        owner.update(dict.fromkeys(fresh, key))
        assert len(fresh) == task["count"]
        task.update(fresh=fresh, area=area)
    assert owner.keys() == manifest.keys()
    cfg = work / "config"
    cfg.mkdir()
    (cfg / "libraries").write_text(str(lib) + "\n")
    shutil.copytree(runtime / "data", work / "data", ignore=shutil.ignore_patterns("*.agdai", "_build"))
    env = dict(os.environ, XDG_DATA_HOME=str(work / "data"), AGDA_DIR=str(cfg))
    for k in ("Agda_datadir", "AGDA_DATA", "AGDA_DATADIR"):
        env.pop(k, None)
    root = Path(subprocess.check_output([agda, "--print-agda-data-dir"], text=True, env=env).strip())
    assert root.is_relative_to(work / "data") and not any(work.rglob("*.agdai"))
    prim = root / "lib/prim"
    for p in prim.rglob("*.agda"):
        n = ".".join(p.relative_to(prim).with_suffix("").parts)
        assert n not in paths
        paths[n] = p
    drivers = {"Check" + k: v["imports"] for k, v in tasks.items()}
    add_drivers({"drivers": drivers}, work, paths)
    (work / "logs").mkdir()
    return agda, env, paths, manifest, prim, tasks, drivers


def run(args):
    work = args.output.resolve()
    work.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    elapsed = lambda: round(time.monotonic() - start, 3)
    status = dict(status="preparing", package_sha256=sha(args.package), compiler_sha256=COMPILER,
                  runner_sha256=sha(Path(__file__)), initial_memory_kib=memory(), attempts=[],
                  jobs=args.jobs, budget_mib=args.budget, peak_tree_rss_kib=0, peak_tree_swap_kib=0)
    running = {}
    done = set()
    seen = set()

    def update():
        status.update(elapsed_seconds=elapsed(), running=sorted(running), finished=len(done),
                      compiled_manifest_modules=len(seen))
        save(work / "status.json", status)

    update()
    try:
        agda, env, paths, manifest, prim, tasks, drivers = prepare(args.package, args.runtime.resolve(), work)
        status.update(status="checking", initial_interfaces=0, manifest_modules=len(manifest),
                      version=subprocess.check_output([agda, "--version"], text=True).strip(),
                      primitive_hashes={n: sha(p) for n, p in paths.items() if prim in p.parents},
                      build_drivers={n: sha(paths[n]) for n in drivers}, stages=list(tasks))
        builtins = set()
        last = -10
        while len(done) < len(tasks):
            for key, (proc, row, log, dot) in list(running.items()):
                row["peak_rss_kib"] = max(row["peak_rss_kib"], resources(proc.pid)[0])
                pid, code, usage = os.wait4(proc.pid, os.WNOHANG)
                if not pid:
                    continue
                proc.returncode = os.waitstatus_to_exitcode(code)
                del running[key]
                row.update(exit=proc.returncode, seconds=elapsed()-row["started"],
                           cpu_seconds=usage.ru_utime+usage.ru_stime, log_sha256=sha(log),
                           peak_rss_kib=max(usage.ru_maxrss, row["peak_rss_kib"]))
                if proc.returncode:
                    raise RuntimeError(f"{key} failed, see {log}")
                text = log.read_text()
                checks = CHECK.findall(text)
                assert all(paths[n] == Path(p) for n, p in checks)
                nodes = set(NODES.findall(dot.read_text()))
                assert nodes <= paths.keys() and row["name"] in nodes
                if key == "Base":
                    builtins = nodes & status["primitive_hashes"].keys()
                assert nodes - manifest.keys() - {row["name"]} <= builtins
                assert nodes & manifest.keys() == tasks[key]["area"], (key, (nodes & manifest.keys()) ^ tasks[key]["area"])
                actual = [n for n, _ in checks if n not in builtins]
                assert sorted(actual) == sorted([*tasks[key]["fresh"], row["name"]]), (key, set(actual) ^ tasks[key]["fresh"])
                assert key == "Base" or not any(n in builtins for n, _ in checks)
                assert not seen & tasks[key]["fresh"]
                seen.update(tasks[key]["fresh"])
                row.update(graph_nodes=len(nodes), graph_sha256=sha(dot), fresh_modules=len(actual)-1,
                           allocated_bytes=int(re.search(r"([\d,]+) bytes allocated in the heap", text)[1].replace(",", "")))
                done.add(key)
                print(elapsed(), key, len(seen), "/", len(manifest), flush=True)
                last = -10

            ready = [k for k, t in tasks.items() if k not in done and k not in running and
                     (k == "Base" or "Base" in done) and set(t["needs"]) <= done]
            for key in sorted(ready, key=lambda k: -tasks[k]["priority"]):
                task = tasks[key]
                if len(running) >= args.jobs:
                    break
                reserved = sum(tasks[n]["reserve"] for n in running)
                if running and (reserved+task["reserve"] > args.budget or
                                memory()["MemAvailable"]//1024 < task["reserve"]+2200):
                    # Once a priority stage is ready, let the current work drain
                    # until it fits. Backfilling here can delay the whole chain.
                    if task["priority"] > 1:
                        break
                    continue
                name = "Check" + key
                log = work / "logs" / (name + ".log")
                dot = log.with_suffix(".dot")
                # Limit heap growth on intermediate imports too. Several of
                # these jobs can overlap while the two pole calculations run.
                size = len(task["area"])
                if size < 550:
                    gc = ["-F2", "-A48M"]
                elif size < 900:
                    gc = ["-F1.4", "-A32M"]
                else:
                    gc = ["-F1.25", "-A8M"]
                cmd = [str(agda), "--safe", "--guardedness", "--profile=modules",
                       "--no-default-libraries", "--library-file="+str(work/"config/libraries"),
                       "-i", "client", "-i", "source", "-i", "cubical",
                       "--dependency-graph="+str(dot), str(paths[name]), "+RTS", "-N1",
                       *gc, "-c", "-M"+str(task["heap"])+"M", "-s", "-RTS"]
                row = dict(name=name, started=elapsed(), command=cmd, peak_rss_kib=0)
                status["attempts"].append(row)
                with log.open("wb") as stream:
                    proc = subprocess.Popen(cmd, cwd=work, env=env, stdout=stream, stderr=subprocess.STDOUT)
                running[key] = proc, row, log, dot
                last = -10
            assert running or len(done) == len(tasks)
            rss, swap = resources(os.getpid())
            status.update(peak_tree_rss_kib=max(rss, status["peak_tree_rss_kib"]),
                          peak_tree_swap_kib=max(swap, status["peak_tree_swap_kib"]))
            if elapsed() - last > 10:
                update()
                last = elapsed()
            if running:
                time.sleep(0.35)

        assert seen == manifest.keys() == tasks["Complete"]["area"]
        status["status"] = "auditing"
        update()
        for n, info in manifest.items():
            assert sha(paths[n]) == info["sha256"]
        report = audit({n: paths[n] for n in seen | builtins | drivers.keys()}, work, prim)
        save(work / "foundations.json", report)
        assert not report["violations"], report["violations"][:3]
        status.update(status="verified", audit_sha256=sha(work/"foundations.json"),
                      cpu_seconds=sum(r["cpu_seconds"] for r in status["attempts"]),
                      allocated_bytes=sum(r["allocated_bytes"] for r in status["attempts"]))
        update()
    except BaseException:
        status.update(status="failed", error=traceback.format_exc())
        update()
        raise
    finally:
        for proc, *_ in running.values():
            proc.terminate()
            proc.wait()


if __name__ == "__main__":
    assert __debug__, "Run without python -O"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--runtime", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=7)
    parser.add_argument("--budget", type=int, default=20900)
    args = parser.parse_args()
    if args.jobs < 1 or args.budget < 14900:
        parser.error("Use a positive job count and a budget of at least 14900 MiB")
    run(args)
