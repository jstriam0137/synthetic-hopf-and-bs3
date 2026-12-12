"""Replay the BS³ low-stem supplement on the pinned Rocq 9.0.1 objects."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from time import perf_counter
import zipfile


HERE = Path(__file__).resolve().parent
MODULES = (
    "StableSuspension", "SphereMaps", "HopfClasses", "WhiteheadParity",
    "JamesComparison", "SecondStem", "LowStems", "CheckLowStems",
)
UNION = "2e4a5cf3ca168f0beaaff490747cdeba947b0de704a14dfe3abe439b80f03bf2"
SOURCES = "31a0e9d28325c71e729132a6a1f33f3d3d037ec21f5c4b4991ea1e838dfa1916"
AXIOMS = "2dcf986d1b74a7736b00c85b81372baaf7dd8a01615f2b4b796b2ed96e3e1cca"
TOOLS = {
    "bin/rocq": "c31c6cab59e5ced247e8d4846bfc6425a47f639f22b1562d5ed257acfb9b4c7d",
    "bin/rocqchk": "f61e2493add610b4669fc8eac7cdd1bddd41016ddc44030fa0ef04968eccb855",
    "lib/rocq-runtime/rocqworker": "e5461bba79fdde1327c4e1b978db77c7f0930af503c1432b580ee096433c4a45",
}
DECLARATION = re.compile(rb"^\s*Print Assumptions\s+([\w.]+)\s*\.", re.M)


def digest(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def verify(path, expected):
    if digest(path) != expected:
        raise ValueError(f"Digest mismatch for {path}")


def encode(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def context(trace):
    report = trace.rpartition("CONTEXT SUMMARY")[2] or trace
    for term in ("* Theory: Set is predicative", "* Theory: Rewrite rules are not allowed",
                 "* Constants/Inductives relying on type-in-type: <none>",
                 "* Constants/Inductives relying on unsafe (co)fixpoints: <none>",
                 "* Inductives whose positivity is assumed: <none>"):
        if term not in report:
            raise ValueError(f"Incomplete or unsafe kernel context, expected {term}")
    return set(report.split("* Axioms:\n", 1)[1].split("\n*", 1)[0].split())


def assumptions(source, trace, permitted):
    """Match Rocq's byte offsets to the original Print Assumptions commands."""
    names = [name.decode() for name in DECLARATION.findall(source)]
    blocks = re.finditer(r"^(?:Axioms:\n(.*?)|Closed under the global context\n)"
                         r"(?=Chars (\d+) - (\d+) \[Print)", trace, re.M | re.S)
    results = {}
    for block in blocks:
        declaration = source[int(block[2]):int(block[3])].decode().split()[-1].rstrip(".")
        used = re.findall(r"^([\w.]+)\s+:", block[1] or "", re.M)
        if (block[1] and not used) or not all(
                any(q == n or q.endswith("." + n) for q in permitted) for n in used):
            raise ValueError(f"Unrecognized assumptions for {declaration}: {used}")
        results[declaration] = used
    if list(results) != names:
        raise ValueError("Missing or repeated endpoint assumption reports")
    return results


def validate_objects(core, supp, records):
    paths = {}
    for name, hashes in records.items():
        branch, rel = name.split("/", 1)
        source = {"core": core, "supplement": supp}[branch] / rel
        obj = source.with_suffix(".vo")
        verify(source, hashes["source"])
        verify(obj, hashes["obj"])
        paths[obj.resolve()] = name
    return paths


def run(args):
    core, supp, job = (p.resolve() for p in (args.core, args.supplement, args.job))
    if job.is_relative_to(core) or job.is_relative_to(supp):
        raise ValueError("Choose a fresh output directory outside both donors")
    modules = MODULES[:MODULES.index(args.through)+1]
    if modules == MODULES and {p.stem for p in HERE.glob("*.v")} != set(modules):
        raise ValueError("The sibling .v files differ from the build order")
    tool = shutil.which("rocq")
    if not tool:
        raise ValueError("Activate the pinned BS³ switch first")
    prefix = Path(tool).resolve().parents[1]
    for name, pin in TOOLS.items():
        verify(prefix / name, pin)
    manifest = supp / "union-manifest.json"
    union = digest(manifest)
    records = json.loads(manifest.read_bytes())
    # A rebuild can change .vo hashes. Accept that case only for a full
    # recursive kernel check with exactly the original source inventory.
    inputs = {n: v["source"] for n, v in records.items()}
    if hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest() != SOURCES:
        raise ValueError("The BS³ and Thom sources differ from the pinned release")
    if union != UNION and not args.recursive:
        raise ValueError("Rebuilt objects require --recursive")
    allowed = context((supp / "kernel-context.txt").read_text())
    if hashlib.sha256("\n".join(sorted(allowed)).encode()).hexdigest() != AXIOMS:
        raise ValueError("Unexpected axioms in the donor context")
    known = validate_objects(core, supp, records)
    print(f"Matched {len(TOOLS)} executables and {len(records)} source/object pairs", flush=True)

    flags = ["-R", core / "hott", "HoTT", "-Q", core / "br", "Octonionic",
             "-Q", core / "local", "", "-R", supp / "hott", "HoTT",
             "-Q", supp / "research", "HopfResearch", "-Q", supp / "whitehead", "WhiteheadCell",
             "-Q", supp / "proofs/HopfAttachment", "HopfAttachment", "-Q", supp / "james", "JamesStage",
             "-Q", supp / "geometry", "", "-Q", supp / "OctonionicIdentities", "OctonionicIdentities",
             "-Q", supp / "QuaternionicAssociativity", "QuaternionicAssociativity",
             "-Q", supp / "laws", "SupplementReuse", "-Q", supp / "client", "BS3Research"]
    job.mkdir(parents=True, exist_ok=False)
    logs = job / "logs"
    logs.mkdir()
    sources, objects, steps, reports, imported = {}, {}, [], {}, set()
    for stem in modules:
        source = stem + ".v"
        shutil.copyfile(HERE / source, job / source)
        sources[source] = digest(job / source)
    compiler = [tool, "compile", "-q", "-noinit", "-indices-matter", "-disallow-sprop"]
    checker = [prefix / "bin/rocqchk", "-indices-matter", "-bytecode-compiler", "no", "-o"]

    def execute(kind, stem, command):
        log = logs / f"{stem}-{kind}.log"
        cmd = [str(x) for x in command]
        start = perf_counter()
        with log.open("wb") as stream:
            proc = subprocess.Popen(cmd, cwd=job, stdout=stream, stderr=subprocess.STDOUT)
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
        row = dict(kind=kind, module=stem, command=cmd, exit=proc.returncode,
                   seconds=perf_counter()-start, cpu_seconds=usage.ru_utime+usage.ru_stime,
                   peak_rss_kib=usage.ru_maxrss, log=log.relative_to(job).as_posix(), log_sha256=digest(log))
        steps.append(row)
        print(f"{kind} {stem}: {row['seconds']:.3f} s, {usage.ru_maxrss:,} KiB", flush=True)
        if proc.returncode:
            raise RuntimeError(f"Exit {proc.returncode}, see {log}")
        return log.read_text()

    def audit(trace, expected):
        checked = set(re.findall(r"^Checking library: (\S+)", trace, re.M))
        files = {(job / p).resolve() for p in re.findall(r"^\[intern (.+?\.vo) \.\.\.", trace, re.M)}
        if not set(expected) <= checked or "Modules were successfully checked" not in trace:
            raise ValueError(f"Missing kernel checks for {expected}")
        if not {(job / (m + ".vo")) for m in expected} <= files or files - known.keys():
            raise ValueError(f"Unexpected kernel inputs: {files - known.keys()}")
        imported.update(known[p] for p in files if not p.is_relative_to(job))
        axioms = context(trace)
        if axioms - allowed:
            raise ValueError(f"Additional axioms in kernel context: {axioms - allowed}")
        steps[-1].update(interned=len(files), checked=len(checked), axioms=sorted(axioms))
        return axioms

    for stem in modules:
        source = stem + ".v"
        data = (job / source).read_bytes()
        times = ["-time"] if DECLARATION.search(data) else []
        compiled = execute("compile", stem, [*compiler, *times, *flags, source])
        obj = job / (stem + ".vo")
        objects[obj.name] = digest(obj)
        known[obj] = obj.name
        checked = execute("check", stem, [*checker, *flags, "-norec", stem])
        permitted = audit(checked, [stem])
        if times:
            reports[stem] = assumptions(data, compiled, permitted)
    if modules == MODULES and not reports.get("CheckLowStems"):
        raise ValueError("No Print Assumptions results for the external client")
    if args.recursive:
        trace = execute("recursive", "closure", [*checker, *flags, *modules])
        audit(trace, modules)
        if steps[-1]["checked"] != steps[-1]["interned"]:
            raise ValueError("Incomplete recursive kernel check")

    for name, pin in sources.items():
        verify(HERE / name, pin)
        verify(job / name, pin)
    for name, pin in objects.items():
        verify(job / name, pin)
    validate_objects(core, supp, records)
    summary = dict(status="verified" if modules == MODULES else "partial",
                   scope="sequential compilation and kernel checks over pinned prebuilt dependencies",
                   modules=modules, recursive=args.recursive, compiler=subprocess.check_output(
                       [tool, "--version"], text=True, cwd=job).strip(),
                   tools=TOOLS, driver_sha256=digest(Path(__file__)), union_sha256=union,
                   source_inventory_sha256=SOURCES, exact_prebuilt_objects=(union == UNION),
                   source_bytes=sum((job / n).stat().st_size for n in sources),
                   object_bytes=sum((job / n).stat().st_size for n in objects),
                   validated_dependencies=len(records), imported_dependencies=sorted(imported),
                   allowed_axioms=sorted(allowed), sources=sources, objects=objects, steps=steps,
                   assumptions=reports, assumption_count=sum(map(len, reports.values())),
                   seconds=sum(s["seconds"] for s in steps),
                   cpu_seconds=sum(s["cpu_seconds"] for s in steps),
                   peak_rss_kib=max(s["peak_rss_kib"] for s in steps),
                   compile_seconds=sum(s["seconds"] for s in steps if s["kind"] == "compile"),
                   check_seconds=sum(s["seconds"] for s in steps if s["kind"] != "compile"))
    archive = job / "evidence.zip"
    verify(manifest, union)
    with zipfile.ZipFile(archive, "x", zipfile.ZIP_DEFLATED) as z:
        z.writestr("summary.json", encode(summary))
        z.write(__file__, "check.py")
        z.write(manifest, manifest.name)
        for name in sources:
            z.write(job / name, name)
        for row in steps:
            z.write(job / row["log"], row["log"])
    summary["evidence_sha256"] = digest(archive)
    (job / "summary.json").write_bytes(encode(summary))
    print(f"{summary['status']}: {len(modules)} modules, {summary['assumption_count']} reports, "
          f"{summary['seconds']:.3f} s, {summary['peak_rss_kib']:,} KiB", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path, help="Prebuilt BS³ core source directory")
    parser.add_argument("supplement", type=Path, help="Prebuilt Thom directory with union-manifest.json")
    parser.add_argument("job", type=Path, help="Fresh working and output directory")
    parser.add_argument("--through", choices=MODULES, default=MODULES[-1],
                        help="Stop after this module and mark a shortened replay partial")
    parser.add_argument("--recursive", action="store_true",
                        help="Also recheck the complete imported dependency closure, which may take a long time")
    run(parser.parse_args())
