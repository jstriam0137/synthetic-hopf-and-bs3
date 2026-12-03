#!/usr/bin/env python3
"""Rebuild and audit the safe Cubical Agda sphere classification on the laptop."""

import argparse
from collections import Counter
import csv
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
import threading
import time
import traceback


HERE = Path(__file__).resolve().parent
AGDA_HASH = "bc92eacf772bb0a937aff5650c5ce0d12bd1c603716fb129be157e4f0e9c1b49"
CLOSURE_HASH = "9d3e87e81726c0ad40fd7329b28d4c180e840ef3ac359f9f39fd6f289403d1c4"
PLAN_HASH = "b084183237138111c3fa87c9385055a3d391a9a4852f78c9503461eec5ee1262"
LIBRARIES = {
    "cubical/cubical.agda-lib": "cc95fd3ef5ec98226f84883b5a8a9e527b21c7bd03901967aa4cb9495f2fdbd1",
    "project/hopf-invariant-one.agda-lib": "71d465ea17fa1066d6224ce372ff7bf09a23593a8911acd4a564177216bf00c3",
}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()



ROOT = "HopfInvariantOne.Continuation.SphericalHopfInvariantOne"
CLIENT = "SphericalDimensionClient"
BUILTIN_SOURCE_HASH = "1bc1049ce7fd12eafac3eab7b8cf822359c9229561b9d1dd2ea321ba326eb13a"
SUFFIXES = (".agda", ".lagda.md")
STAGES = """
Geometry.ColoredJoinAttachmentUpdate SteenrodSource.CoefficientShifts
Geometry.ColoredJoinGeometricMatrixModel Serre.AdmissibleFiberMaskWindow
Geometry.EMAdmissiblePrimitiveSlice Geometry.EMAdmissibleRowEquation Geometry.CanonicalSphereAdamsTower
Continuation.AdjacentExtVanishing Continuation.SmashStaircaseCohomology
Continuation.CanonicalDiagonalWindow Continuation.CanonicalProductSphereWindow Continuation.WangQuarticBarCycle
Continuation.GradedSphericalOperation Continuation.RegradedBarWordExtension
Continuation.ConvolutionBarHomotopyEvaluation Continuation.CanonicalSuspendedBarPair Continuation.CanonicalRightAxisRead
Continuation.NativeOneSidedProduct Continuation.NativeCartesianLeftRead
Geometry.ChosenSecondContraction Geometry.FiniteSecondMilnorReadInjection
Continuation.WangNativeLeftVanishing Continuation.StaircaseCartesianRawHead
Continuation.StaircaseSphericalChainMap Continuation.SlantedWangBarLaws
Continuation.WangCommonCappedWitness Continuation.DyadicSlantedCappedAugmentation
Continuation.DyadicSphericalRowComparison Continuation.WangAdjacentProductWindow Continuation.WangAdjacentSphericalStep
Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation15
Hopf.Cochains.UniformGridMultiplication Hopf.Carriers.RankBounded.CanonicalEvaluation8
Hopf.Spheres.UnitSectionsThroughRefinement8 Hopf.Spheres.Octonionic
Geometry.FiniteJoinFifteenExclusion Geometry.CanonicalSixStageDetectedMilnorHit
Continuation.CutoffNonzeroZigzag Continuation.WangCutoffBase Continuation.WangCommonBase
""".split()
HEAVY_ANCHORS = {"HopfInvariantOne.Geometry.ChosenSecondContraction",
                 "HopfInvariantOne.Geometry.FiniteSecondMilnorReadInjection",
                 "HopfInvariantOne.Continuation.WangAdjacentProductWindow"}
IMPORT = re.compile(r"\bimport\s+([^\s(){};,\"@]+)")
PRAGMA = re.compile(r"\{-#\s*(\w+)(.*?)#-}", re.S)
UNSAFE_FLAGS = frozenset("""
--two-level --with-K --allow-unsolved-metas --allow-incomplete-matches --no-positivity-check
--no-termination-check --no-universe-check --type-in-type --omega-in-omega --sized-types
--rewriting --injective-type-constructors --experimental-irrelevance --irrelevant-projections
--no-safe --no-cubical --cubical-compatible --prop
""".split())
UNSAFE_PRAGMAS = {"TERMINATING", "NON_TERMINATING", "NO_POSITIVITY_CHECK", "NO_UNIVERSE_CHECK",
                  "NO_COVERAGE_CHECK", "REWRITE", "POLARITY", "INJECTIVE", "FOREIGN", "COMPILE", "BUILTIN"}


def save(path, data):
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(data, ensure_ascii=False, sort_keys=True, indent=2) + "\n")
    temp.replace(path)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_file(name):
    return name.endswith(SUFFIXES + (".agda-lib",))


def isolate_builtins(installed, work, env):
    dest = work/"compiler-data"/"agda"/installed.name/"lib/prim"
    hashes = {}
    for path in (installed/"lib/prim").rglob("*"):
        if not path.is_file() or not source_file(path.name):
            continue
        rel = path.relative_to(installed/"lib/prim")
        to = dest/rel
        to.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(path,to)
        hashes[str(rel)] = digest(to)
    encoded = json.dumps(hashes,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode()
    if sha(encoded) != BUILTIN_SOURCE_HASH:
        raise ValueError("Pinned compiler builtin sources differ")
    env["XDG_DATA_HOME"] = str(work/"compiler-data")
    return dest, hashes


def stage_sources(work, prim):
    recorded = json.loads((HERE / "evidence/clean/verified-foundations.json").read_text())
    hashes = {name: info["sha256"] for name, info in recorded.items()}
    encoded = json.dumps(hashes, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    if sha(encoded) != CLOSURE_HASH:
        raise ValueError("The recorded client source closure differs from the verified release")

    modules = {}
    files = {}
    for rel, expected in LIBRARIES.items():
        src, dst = HERE / rel, work / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        if digest(dst) != expected:
            raise ValueError(f"Library definition differs: {rel}")
        files[rel] = expected

    for name, row in recorded.items():
        layer = row["layer"]
        if layer not in {"project", "client", "cubical", "compiler"}:
            raise ValueError(f"Unknown layer for {name}: {layer}")
        relstem = Path(*name.split("."))
        folder = "compiler-primitives" if layer == "compiler" else layer
        matches = [path for suffix in SUFFIXES
                   if (path := HERE / folder / relstem.with_suffix(suffix)).is_file()]
        if len(matches) != 1:
            raise ValueError(f"Expected one source for {name}, found {len(matches)}")
        src = matches[0]
        origin = src.relative_to(HERE).as_posix()
        if layer == "compiler":
            dst = prim / src.relative_to(HERE / folder)
            if digest(src) != row["sha256"]:
                raise ValueError(f"Bundled builtin reference differs: {name}")
        else:
            dst = work / origin
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
        if digest(dst) != row["sha256"]:
            raise ValueError(f"Source differs from recorded client closure: {name}")
        rel = dst.relative_to(work).as_posix()
        files[rel] = row["sha256"]
        modules[name] = dict(path=rel, sha256=row["sha256"], origin=origin, layer=layer)
    save(work / "sources.json", files)
    save(work / "modules.json", modules)
    return modules


def code_and_pragmas(text, literate):
    if literate:
        text = "\n".join(re.findall(r"^\s*```agda[^\n]*\n(.*?)^\s*```[^\n]*$", text, re.M | re.S))
    # Strip nested ordinary comments and strings while retaining real pragmas.
    # This is an audit/indexing pass. The accepting graph comes from Agda.
    tokens = re.compile(r'\{-#|\{-|-\}|--|"')
    code = []
    pragmas = []
    i = 0
    depth = 0
    while m := tokens.search(text, i):
        if not depth:
            code.append(text[i:m.start()])
        token = m[0]
        i = m.end()
        if depth:
            depth += int(token.startswith("{-")) - int(token == "-}")
        elif token == "{-#":
            end = text.index("#-}", i) + 3
            pragmas.extend(PRAGMA.findall(text[m.start():end]))
            i = end
            code.append(" ")
        elif token == "{-":
            depth = 1
            code.append(" ")
        elif token == "--":
            i = text.find("\n", i)
            if i < 0:
                i = len(text)
        elif token == '"':
            while i < len(text):
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            code.append(" ")
        else:
            code.append(token)
    if depth:
        raise ValueError("Unclosed source comment during lexical audit")
    code.append(text[i:])
    return "".join(code), pragmas


def reach(edges, name):
    visited = set()
    todo = [name]
    while todo:
        mod = todo.pop()
        if mod not in visited:
            visited.add(mod)
            todo.extend(edges.get(mod, ()))
    return visited


class Inspector:
    def __init__(self, work, modules):
        self.work = work
        self.modules = modules
        self.edges = {}
        self.details = {}

    def scan(self, name):
        if name in self.edges:
            return
        if name not in self.modules:
            raise ValueError(f"No staged source for {name}")
        info = self.modules[name]
        path = self.work / info["path"]
        if digest(path) != info["sha256"]:
            raise ValueError(f"Source changed while inspecting {name}")
        code, pragmas = code_and_pragmas(path.read_text(encoding="utf-8-sig"), path.name.endswith(".md"))
        imports = sorted(set(IMPORT.findall(code)))
        self.edges[name] = imports
        options = [opt for key, body in pragmas if key == "OPTIONS" for opt in body.split()]
        privileged = sorted(set(re.findall(r"(?<![\w‐-])(?:postulate|primitive|SSet(?:ω|₀)?|primTrustMe|primEraseEquality)(?![\w‐-])", code)))
        directives = [(key, body.strip()) for key, body in pragmas if key != "OPTIONS"]
        alerts = sorted((set(options) & UNSAFE_FLAGS) | {k for k, _ in directives if k in UNSAFE_PRAGMAS} |
                        set(privileged) | {m for m in imports if m.startswith(("Agda.Builtin.TrustMe","Agda.Builtin.Equality.Erase"))})
        self.details[name] = dict(options=options, declarations_of_interest=privileged, pragmas=directives, review=alerts)
        for dep in imports:
            self.scan(dep)


def ordered_stages(edges):
    closure = reach(edges, ROOT)
    candidates = [name if name.startswith("Hopf.") else "HopfInvariantOne." + name for name in STAGES]
    chosen = [n for n in candidates if n in closure]
    # Schedule prerequisite anchors first and skip small residual batches.
    ordered = []
    def visit(name):
        if name in ordered:
            return
        deps = reach(edges, name) - {name}
        for c in chosen:
            if c in deps:
                visit(c)
        ordered.append(name)
    for c in chosen:
        visit(c)
    covered = set()
    plan = []
    for name in ordered + [ROOT, CLIENT]:
        fresh = reach(edges, name) - covered
        if len(fresh) >= 25 or name in HEAVY_ANCHORS or name in (ROOT, CLIENT):
            plan.append(dict(module=name, new_static_modules=len(fresh)))
            covered.update(fresh)
    return plan


def graph_closure(dot, root):
    source = dot.read_text()
    nodes = dict(re.findall(r'^\s*(m\d+)\s*\[label="([^"]+)"\]\s*;', source, re.M))
    edges = {name: [] for name in nodes.values()}
    for a, b in re.findall(r'(m\d+)\s*->\s*(m\d+)\s*;', source):
        edges[nodes[a]].append(nodes[b])
    if root not in edges or len(nodes) != len(edges):
        raise ValueError(f"Malformed dependency graph for {root}")
    closure = reach(edges, root)
    if closure != set(edges):
        raise ValueError(f"Unexpected unreachable vertices in {root} dependency graph")
    return closure


def audit(work, inspector, names, tag):
    report = {}
    blockers = {}
    for n in sorted(names):
        inspector.scan(n)
        info = inspector.modules[n]
        path = work / info["path"]
        if digest(path) != info["sha256"]:
            raise ValueError(f"Source changed during build: {n}")
        details = inspector.details[n]
        report[n] = dict(**info, imports=inspector.edges[n], **details)
        # This single pinned Cubical library file explicitly re-exports the
        # builtin sort alongside Level. Its bodies use no strict backend.
        builtin_sort_export = (n == "Cubical.Core.Primitives" and info["layer"] == "cubical"
            and info["sha256"] == "504e5d844cc67c23f0ea6702ac94ec124e24c7721b2f00a4d8fef7e6dd16ec6d"
            and details["review"] == ["SSet"])
        if builtin_sort_export:
            report[n]["review_resolution"] = "Source-pinned public import of builtin SSet from Agda.Primitive; no project strict sort or construction."
        elif info["layer"] != "compiler" and details["review"]:
            blockers[n] = details["review"]
    save(work / (tag + "-foundations.json"), report)
    summary = dict(modules=len(report), layers=dict(Counter(m["layer"] for m in report.values())),
                   source_review_required=blockers, libraries={}, options={}, compiler_builtins=[])
    for lib in sorted(work.glob("*/*.agda-lib")):
        body = lib.read_text()
        flags = re.findall(r"^flags:\s*(.*?)$", body, re.M)
        summary["libraries"][str(lib.relative_to(work))] = dict(contents=body, sha256=digest(lib))
        bad = sorted(set(" ".join(flags).split()) & UNSAFE_FLAGS)
        if bad:
            blockers[str(lib.relative_to(work))] = bad
    for n, m in report.items():
        for flag in m["options"]:
            summary["options"][flag] = summary["options"].get(flag, 0) + 1
        if m["layer"] == "compiler":
            summary["compiler_builtins"].append(n)
    save(work / (tag + "-audit-summary.json"), summary)
    if blockers:
        raise ValueError(f"Foundation review required: see {tag}-audit-summary.json")


def proc_fields(path):
    rows = (line.split(":",1) for line in path.read_text().splitlines() if ":" in line)
    return {k:int(v.split()[0]) for k,v in rows if v.split() and v.split()[0].isdigit()}


def swap_pages():
    return {k:int(v) for k,v in (s.split() for s in Path("/proc/vmstat").read_text().splitlines()) if k in ("pswpin","pswpout")}


class Monitor:
    """Sample simultaneous RSS, anonymous swap and WSL swap for the whole driver tree."""
    def __init__(self, work, start):
        self.started = start
        self.work = work
        self.stop_event = threading.Event()
        self.summary = dict(period_seconds=0.5, samples=0, peak_aggregate_rss_kib=0, peak_aggregate_vmswap_kib=0,
                            peak_wsl_swap_used_kib=0, min_wsl_available_kib=proc_fields(Path("/proc/meminfo"))["MemAvailable"],
                            wsl_swap_pages_at_start=swap_pages(), wsl_swap_start_kib=self.system_swap())
        self.error = None
        self.monitor = threading.Thread(target=self.worker)

    @staticmethod
    def system_swap():
        mem = proc_fields(Path("/proc/meminfo"))
        return mem["SwapTotal"]-mem["SwapFree"]

    def worker(self):
        try:
            with (self.work/"resources.csv").open("w",newline="") as out:
                writer = csv.writer(out)
                writer.writerow(("elapsed_seconds","processes","aggregate_rss_kib","aggregate_vmswap_kib","wsl_available_kib","wsl_swap_used_kib"))
                while True:
                    children = {}
                    for p in Path("/proc").iterdir():
                        if not p.name.isdigit():
                            continue
                        try:
                            ppid = int((p/"stat").read_text().rsplit(")",1)[1].split()[1])
                            children.setdefault(ppid, []).append(int(p.name))
                        except (FileNotFoundError, ProcessLookupError):
                            continue
                    rss = swap = count = 0
                    for pid in reach(children,os.getpid()):
                        try:
                            fields = proc_fields(Path(f"/proc/{pid}/status"))
                        except (FileNotFoundError, ProcessLookupError):
                            continue
                        rss += fields.get("VmRSS",0)
                        swap += fields.get("VmSwap",0)
                        count += 1
                    mem = proc_fields(Path("/proc/meminfo"))
                    sys_swap = mem["SwapTotal"]-mem["SwapFree"]
                    writer.writerow((round(time.monotonic()-self.started,3),count,rss,swap,mem["MemAvailable"],sys_swap))
                    out.flush()
                    s = self.summary
                    s["samples"] += 1
                    s["peak_aggregate_rss_kib"] = max(s["peak_aggregate_rss_kib"],rss)
                    s["peak_aggregate_vmswap_kib"] = max(s["peak_aggregate_vmswap_kib"],swap)
                    s["peak_wsl_swap_used_kib"] = max(s["peak_wsl_swap_used_kib"],sys_swap)
                    s["min_wsl_available_kib"] = min(s["min_wsl_available_kib"],mem["MemAvailable"])
                    if self.stop_event.wait(s["period_seconds"]):
                        break
        except Exception:
            self.error = traceback.format_exc()

    def finish(self):
        self.stop_event.set()
        self.monitor.join()
        self.summary["wsl_swap_pages_at_end"] = swap_pages()
        self.summary["wsl_swap_end_kib"] = self.system_swap()
        if self.error:
            raise RuntimeError(self.error)
        if not self.summary["samples"]:
            raise RuntimeError("Resource sampling failed")


def cpu_usage():
    stats = [resource.getrusage(who) for who in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN)]
    return dict(user_seconds=sum(s.ru_utime for s in stats),system_seconds=sum(s.ru_stime for s in stats))


def host():
    info = dict(platform=platform.platform(), cpu_count=os.cpu_count(),
                meminfo_kib=proc_fields(Path("/proc/meminfo")),swap_pages=swap_pages())
    powershell = Path("/mnt/c/Windows/System32/WindowsPowerShell/v1.0/powershell.exe")
    if powershell.exists():
        command = ("$os=Get-CimInstance Win32_OperatingSystem; "
                   "$cs=Get-CimInstance Win32_ComputerSystem; "
                   "[pscustomobject]@{physical_bytes=$cs.TotalPhysicalMemory;free_kib=$os.FreePhysicalMemory;"
                   "pagefile_free_kib=$os.FreeSpaceInPagingFiles;system_drive_free_bytes="
                   "(Get-PSDrive -Name C).Free}|ConvertTo-Json -Compress")
        try:
            result = subprocess.run([powershell,"-NoProfile","-NonInteractive","-Command",command],
                                    capture_output=True,text=True,timeout=20,check=True)
            info["windows"] = json.loads(result.stdout)
        except (OSError,ValueError,subprocess.SubprocessError) as e:
            info["windows_measurement_error"] = str(e)
    return info


def compile_module(work, module, filename, agda, heap, env, client=False):
    graph = work / (module + ".dot")
    log = work / (module + ".log")
    # The project, Cubical library and client declare their Cubical modes. A global
    # --cubical would also enable Glue in fresh cubical-compatible compiler builtins.
    cmd = [str(agda), "--safe", "--no-default-libraries",
           "-i", str(work/"project"), "-i", str(work/"cubical")]
    if client:
        cmd += ["-i", str(work/"client")]
    cmd += ["--dependency-graph=" + str(graph), str(work/filename),
            "+RTS","-N1","-M"+str(heap)+"M","-F1.25","-A8M","-c","-RTS"]
    started = time.monotonic()
    before = cpu_usage()
    with log.open("wb") as stream:
        status = subprocess.run(cmd,stdout=stream,stderr=subprocess.STDOUT,env=env,cwd=work).returncode
    after = cpu_usage()
    # Retain the full diagnostic text with location-independent root names.
    def portable(value):
        return value.replace(str(work), "$WORK").replace(str(agda), "$AGDA")
    raw = log.read_bytes()
    log.write_bytes(raw.replace(os.fsencode(work), b"$WORK").replace(os.fsencode(agda), b"$AGDA"))
    return dict(module=module, command=[portable(a) for a in cmd], exit_code=status, seconds=time.monotonic()-started,
                cpu={k:after[k]-v for k,v in before.items()}, log_sha256=digest(log), source_sha256=digest(work/filename))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run",action="store_true",help="compile; without this flag only stage and audit sources")
    parser.add_argument("--staged-runs",type=Path,default=Path(tempfile.gettempdir()))
    parser.add_argument("--runtime", type=Path, default=os.environ.get("AGDA_RUNTIME"),
                        help="Agda runtime directory containing agda and data/ (or set AGDA_RUNTIME)")
    parser.add_argument("--heap-mib",type=int,default=22016,help="maximum GHC heap of the sole Agda worker")
    args = parser.parse_args()
    if args.heap_mib <= 0:
        parser.error("--heap-mib must be positive")
    if args.runtime is None:
        parser.error("Set AGDA_RUNTIME or supply --runtime")
    runtime = args.runtime.resolve()
    agda = runtime/"agda"
    if digest(agda) != AGDA_HASH:
        parser.error("Compiler hash differs from pinned Agda")
    args.staged_runs.mkdir(parents=True,exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="hio-classification-",dir=args.staged_runs)).resolve()
    print(work,flush=True)
    env = dict(os.environ, XDG_DATA_HOME=str(runtime/"data"), AGDA_DIR=str(work/"agda-config"))
    env.pop("Agda_datadir",None)
    env.pop("AGDA_EXEC",None)
    env.pop("GHCRTS",None)
    (work/"agda-config").mkdir()
    agda_data = Path(subprocess.check_output([agda,"--print-agda-dir"],env=env,text=True).strip()).resolve()
    if not agda_data.is_relative_to((runtime/"data").resolve()):
        raise ValueError(f"Unexpected compiler data directory {agda_data}")
    prim, builtin_hashes = isolate_builtins(agda_data,work,env)
    private_data = Path(subprocess.check_output([agda,"--print-agda-dir"],env=env,text=True).strip()).resolve()
    if private_data/"lib/prim" != prim:
        raise ValueError("Compiler did not select the fresh builtin directory")
    pinned = dict(compiler_sha256=AGDA_HASH,client_module_hashes_sha256=CLOSURE_HASH,
                  version=subprocess.check_output([agda,"--version"],env=env,text=True).strip(),
                  driver_sha256=digest(Path(__file__)))
    before_host = host()
    save(work/"host-before.json",before_host)
    modules = stage_sources(work, prim)
    inspector = Inspector(work, modules)
    inspector.scan(ROOT)
    inspector.scan(CLIENT)
    static = reach(inspector.edges,CLIENT)
    if ROOT not in static or modules[CLIENT]["layer"] != "client":
        raise ValueError("The independent client does not import the classification")
    audit(work,inspector,static,"preflight")
    plan = ordered_stages(inspector.edges)
    save(work/"plan.json",plan)
    reference_plan = json.loads((HERE / "evidence/clean/plan.json").read_text())
    if plan != reference_plan or digest(work / "plan.json") != PLAN_HASH:
        raise ValueError("Compiler stages differ from the measured replay")
    if static != set(modules):
        raise ValueError("The staged, recorded and explicit-import client closures must agree")
    pinned.update(sources_sha256=digest(work/"sources.json"),modules_sha256=digest(work/"modules.json"),
                  builtin_sources_sha256=BUILTIN_SOURCE_HASH,compiler_builtins=builtin_hashes)
    save(work/"pins.json",pinned)
    receipt = dict(status="prepared", scope="source-only project, Cubical and compiler builtins; installed native compiler",
                   started_compilation=False,concurrency=1,heap_mib=args.heap_mib,agda_dir="$WORK/agda-config",
                   xdg_data_home="$WORK/compiler-data",source_manifest_sha256=pinned["sources_sha256"],
                   plan_sha256=digest(work/"plan.json"),static_count=len(static),
                   preflight_disk_free=shutil.disk_usage(work).free,runs=[])
    save(work/"receipt.json",receipt)
    print(f"Preflight passed: {len(static)} explicit-import modules, {len(plan)} compiler stages including the external client.",flush=True)
    if not args.run:
        return
    mem = proc_fields(Path("/proc/meminfo"))
    if args.heap_mib * 1024 + 2 * 1024**2 > mem["MemAvailable"]:
        msg = "Insufficient available WSL headroom for the configured heap plus 2 GiB; see host-before.json"
        receipt.update(status="insufficient-headroom",error=msg)
        save(work/"receipt.json",receipt)
        raise RuntimeError(msg)
    if any(next((work/root).rglob("*.agdai"),None) for root in ("project","cubical","client","compiler-data")):
        raise ValueError("A proof interface appeared before the measured build")
    started = time.monotonic()
    cpu_start = cpu_usage()
    monitor = Monitor(work,started)
    monitor.monitor.start()
    receipt.update(status="running",started_compilation=True,start_unix=time.time())
    save(work/"receipt.json",receipt)
    try:
        closures = {}
        for stage in plan:
            n = stage["module"]
            receipt["active_module"] = n
            save(work/"receipt.json",receipt)
            if n == CLIENT and next((work/"client").rglob("*.agdai"),None):
                raise ValueError("Client freshness check failed")
            row = compile_module(work,n,modules[n]["path"],agda,args.heap_mib,env,n==CLIENT)
            receipt["runs"].append(row)
            save(work/"receipt.json",receipt)
            print(f"{n}  exit={row['exit_code']}  {row['seconds']:.3f}s",flush=True)
            if row["exit_code"] != 0:
                raise RuntimeError(f"Compilation failed in {n}; see full compiler log")
            graph = work/(n+".dot")
            closure = graph_closure(graph,n)
            closures[n] = closure
            row["graph_sha256"] = digest(graph)
            row["closure_size"] = len(closure)
        actual = closures[CLIENT]
        if actual != set(modules) or ROOT not in actual or not closures[ROOT] <= actual or any(not c <= actual for c in closures.values()):
            raise ValueError("Built stages do not belong to the full client/endpoint closure")
        if closures[ROOT] != reach(inspector.edges, ROOT):
            raise ValueError("The compiler endpoint graph differs from its audited source closure")
        if (static - actual) or (actual - static - {n for n in actual if n.startswith("Agda.")}):
            raise ValueError(f"Static and checker closure differ; missing={sorted(static-actual)}, extra={sorted(actual-static)}")
        audit(work,inspector,actual,"verified")
        save(work/"endpoint-closure.json",{n:modules[n] for n in sorted(closures[ROOT])})
        receipt.update(status="verified",active_module=None,actual_endpoint_modules=len(closures[ROOT]),actual_client_modules=len(actual),
                       endpoint_closure_sha256=digest(work/"endpoint-closure.json"),
                       foundations_sha256=digest(work/"verified-foundations.json"))
    except BaseException as e:
        receipt.update(status="failed",error=str(e))
        raise
    finally:
        try:
            monitor.finish()
        except Exception as e:
            receipt.update(status="failed",resource_measurement_error=str(e))
            raise
        finally:
            elapsed = time.monotonic()-started
            after_cpu = cpu_usage()
            receipt.update(seconds=elapsed,cpu={k:after_cpu[k]-v for k,v in cpu_start.items()},
                           resources=monitor.summary,resources_sha256=digest(work/"resources.csv"),
                           under_7200_seconds=receipt["status"]=="verified" and elapsed<7200,
                           final_disk_free=shutil.disk_usage(work).free)
            save(work/"receipt.json",receipt)
        save(work/"host-after.json",host())
    print(f"Verified the endpoint and external client in {receipt['seconds']:.3f}s. "
          f"Under 7,200 seconds: {receipt['under_7200_seconds']}. Receipt: {work/'receipt.json'}",flush=True)
    if not receipt["under_7200_seconds"]:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
