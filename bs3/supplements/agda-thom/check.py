"""Check the BS³ supplement against the two frozen source distributions (Linux/WSL)."""
import argparse
import hashlib
import json
import os
from pathlib import Path
from datetime import datetime, timezone
import re
import resource
import runpy
import shutil
import subprocess
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
BS3 = HERE / "inputs/bs3-cubical-three-doublings-20261128-internal.zip"
RESEARCH = HERE / "inputs/shared-hopf-research-cubical-0ccbbbb90ce5e202.zip"
if not BS3.exists():
    BS3 = HERE / "../../bundles" / BS3.name
if not RESEARCH.exists():
    RESEARCH = HERE / "../../../uniform-hopf-optimization/research-thom-kernel/agda-kernel/combined" / RESEARCH.name
CLIENTS = ["SphereMapThom", "BS3Thom", "BS3SuspensionKernel", "BS3PlaneClasses"]


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify_closure(work, runtime, archives, names):
    """Bind the terminal dependency graphs to the two upstream source archives."""
    with ZipFile(archives[0]) as z:
        base = json.loads(z.read("manifest.json"))["modules"]
    with ZipFile(archives[1]) as z:
        research = json.loads(z.read("sources.json"))
    modules = {}
    for name in names:
        graph = (work / (name + ".dot")).read_text()
        closure = set(re.findall(r'label="([^"]+)"', graph))
        if name not in closure:
            raise ValueError("dependency graph omits " + name)
        for dep in closure - modules.keys():
            rel = dep.replace(".", "/") + ".agda"
            choices = [p for p in (work / "project" / rel, work / "cubical" / rel,
                                    runtime / "data/agda/2.9.0/lib/prim" / rel) if p.is_file()]
            if len(choices) != 1 or dep.startswith(("Hopf.Spheres.", "Hopf.Finite")):
                raise ValueError("ambiguous, missing or grid-specific dependency: " + dep)
            expected = {m[dep]["sha256"] for m in (base, research) if dep in m}
            if (HERE / rel).is_file():
                expected.add(sha(HERE / rel))
            actual = sha(choices[0])
            if expected != {actual}:
                raise ValueError("unrecognized or divergent dependency: " + dep)
            modules[dep] = actual
    (work / "checked-source-closure.json").write_text(json.dumps(modules, sort_keys=True, indent=2) + "\n")
    with ZipFile(archives[0]) as z:
        audit_file = work / "source_audit.py"
        audit_file.write_bytes(z.read("source_audit.py"))
    primitive_root = runtime / "data/agda/2.9.0/lib/prim"
    source_paths = {}
    for n in modules:
        rel = n.replace(".", "/") + ".agda"
        source_paths[n] = next(p for p in (work / "project"/rel, work / "cubical"/rel, primitive_root/rel)
                               if p.is_file())
    foundations = runpy.run_path(str(audit_file))["audit"](source_paths, work, primitive_root)
    (work / "foundations.json").write_text(json.dumps(foundations, indent=2) + "\n")
    if foundations["violations"]:
        raise ValueError(foundations["violations"])
    return len(modules)


def resources(pid):
    rss = swap = 0
    pending = [pid]
    while pending:
        child = pending.pop()
        proc = Path("/proc") / str(child)
        try:
            pending.extend(map(int, (proc / "task" / str(child) / "children").read_text().split()))
            lines = (proc / "status").read_text().splitlines()
        except (FileNotFoundError, ProcessLookupError):
            continue
        rss += sum(int(v.split()[1]) for v in lines if v.startswith("VmRSS:"))
        swap += sum(int(v.split()[1]) for v in lines if v.startswith("VmSwap:"))
    memory = dict((m[1], int(m[2])) for m in re.finditer(r"^(SwapTotal|SwapFree):\s*(\d+)", Path("/proc/meminfo").read_text(), re.M))
    return rss, swap, memory["SwapTotal"] - memory["SwapFree"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="new native directory (retained with logs and checked interfaces)")
    parser.add_argument("--runtime", type=Path, default=Path(os.environ.get("AGDA_RUNTIME", "/home/user/octo-c151-20261120/agda/runtime")))
    parser.add_argument("--bs3-archive", type=Path, default=BS3)
    parser.add_argument("--research-archive", type=Path, default=RESEARCH)
    parser.add_argument("--warm", type=Path, help="copy the earlier supplement's compiled project and Cubical trees")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    archives = [args.bs3_archive.resolve(strict=True), args.research_archive.resolve(strict=True)]
    archive_hashes = [sha(p) for p in archives]
    if archive_hashes != ["ec6e85464920e284c08c332c2ad112074e05338337581b66c427c319e95c3e04",
                          "d1119f4fc6f1bd399cffbc9f2e5bce19f2f42cec777169631844c621c646791a"]:
        raise ValueError("unexpected source distribution")
    if args.warm:
        previous = json.loads((args.warm / "receipt.json").read_bytes())
        if previous["source_archives"] != archive_hashes:
            raise ValueError("warm input archive mismatch")
        for root in ["project", "cubical"]:
            shutil.copytree(args.warm / root, work / root)
    with ZipFile(archives[0]) as base, ZipFile(archives[1]) as supplement:
        spec = json.loads(base.read("manifest.json"))
        for archive, prefix, dest in [(base, "project/", "project"), (base, "cubical/", "cubical"),
                                      (supplement, "dependencies/cubical/", "cubical"),
                                      (supplement, "supplement/HopfKernel/", "project/HopfKernel"),
                                      (supplement, "supplement/HopfResearch/", "project/HopfResearch")]:
            for name in archive.namelist():
                if not name.startswith(prefix) or not name.endswith((".agda", ".agda-lib")):
                    continue
                if name.endswith("FiniteThom.agda"):
                    continue
                path = work / dest / name[len(prefix):]
                data = archive.read(name)
                if path.exists() and path.read_bytes() != data:
                    raise ValueError("inconsistent shared dependency: " + name)
                path.parent.mkdir(parents=True, exist_ok=True)
                if not path.exists():
                    path.write_bytes(data)
    agda = args.runtime.resolve() / "agda"
    if sha(agda) != spec["agda_sha256"]:
        raise ValueError("Agda executable differs from the clean BS³ replay")
    env = dict(os.environ, XDG_DATA_HOME=str(agda.parent / "data"))
    for key in ("AGDA_DIR", "AGDA_DATA", "AGDA_DATADIR", "Agda_datadir"):
        env.pop(key, None)
    own = sorted(HERE.glob("*.agda"))
    for path in own:
        dest = work / "project" / path.name
        if not dest.exists() or sha(path) != sha(dest):
            dest.write_bytes(path.read_bytes())
    steps = ["SphereMapThom", "HopfKernel.Brunerie"]
    order = spec["build_order"]
    steps += order[:order.index("SyntheticGeometry.BS3.QuaternionicConsequences")+1]
    steps += ["BS3Thom", "BS3SuspensionKernel", "BS3PlaneClasses"]
    if args.warm:
        steps = CLIENTS
    initial_interfaces = sum(1 for _ in work.rglob("*.agdai"))
    if not args.warm and initial_interfaces:
        raise ValueError("a clean source tree contained compiled interfaces")
    receipt = {"source_archives": archive_hashes, "compiler": sha(agda),
               "version": subprocess.check_output([agda, "--version"], env=env, text=True).strip(),
               "driver_sha256": sha(Path(__file__)), "concurrency": 1,
               "started_utc": datetime.now(timezone.utc).isoformat(), "logical_cpus": os.cpu_count(),
               "warm_from": str(args.warm.resolve()) if args.warm else None,
               "initial_interfaces": initial_interfaces, "installed_toolchain_seconds_included": 0,
               "resource_measurement": "sampled sum of supervisor and descendants at 200 ms intervals",
               "peak_aggregate_rss_kib": 0, "peak_process_swap_kib": 0, "peak_wsl_swap_kib": 0,
               "supplement": {p.name: sha(p) for p in own}, "commands": [], "passed": False}
    start = time.monotonic()
    cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
    for name in steps:
        path = work / "project" / (name.replace(".", "/") + ".agda")
        cmd = [str(agda), "--safe", "--cubical", "--guardedness", "--no-default-libraries",
               "-i", str(work / "project"), "-i", str(work / "cubical"),
               "--dependency-graph=" + str(work / (name + ".dot")), str(path),
               "+RTS", "-N1", "-M5120M", "-A16M", "-c", "-RTS"]
        before = time.monotonic()
        log = work / (name + ".log")
        peak = 0
        with log.open("wb") as f, subprocess.Popen(cmd, cwd=work, env=env, stdout=f, stderr=subprocess.STDOUT) as compiler:
            while compiler.poll() is None:
                rss, swap, system_swap = resources(os.getpid())
                peak = max(peak, rss)
                receipt["peak_process_swap_kib"] = max(receipt["peak_process_swap_kib"], swap)
                receipt["peak_wsl_swap_kib"] = max(receipt["peak_wsl_swap_kib"], system_swap)
                time.sleep(0.2)
            rc = compiler.returncode
        receipt["commands"].append({"module": name, "command": cmd, "exit": rc, "seconds": time.monotonic()-before,
                                    "aggregate_rss_kib": peak, "log_sha256": sha(log)})
        receipt["peak_aggregate_rss_kib"] = max(receipt["peak_aggregate_rss_kib"], peak)
        if rc == 0 and name == steps[-1]:
            try:
                receipt["checked_source_modules"] = verify_closure(work, agda.parent, archives, CLIENTS)
                receipt["closure_sha256"] = sha(work / "checked-source-closure.json")
                receipt["foundations_sha256"] = sha(work / "foundations.json")
                receipt["passed"] = True
            except (ValueError, OSError) as error:
                receipt["validation_error"] = str(error)
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        receipt.update(elapsed=time.monotonic()-start, user_cpu_seconds=after.ru_utime-cpu.ru_utime,
                       system_cpu_seconds=after.ru_stime-cpu.ru_stime)
        (work / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        if rc or "validation_error" in receipt:
            raise SystemExit(receipt.get("validation_error", log.read_text()[-1500:]))


if __name__ == "__main__":
    main()
