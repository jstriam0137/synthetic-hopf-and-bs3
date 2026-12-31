"""Replay the through-twenty extension and the public statements on Linux or WSL."""
import argparse
import contextlib
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
import zipfile

PACKAGE = Path(__file__).resolve().parent
REPO = PACKAGE.parents[1]
BASELINE = "f24e846b5483d170744a9b2b63096dfcce83217e09248319acfd32846c7cf7e1"
SUPERSEDED = {"SigmaIndivisible", "KappaSeparation", "SqEightAdem", "SqEightFactor"}
ROOTS = ("extra", "local", "client", "source", "cubical")
FLAGS = ["--safe", "--guardedness", "--no-default-libraries", "--no-caching"]
HEAP = 25000
POOL = "0478733239dcc541b1d1ab16a08314495c4c574161400d1beb56d26dc3c84029"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def dependencies(base, thirteen, agda):
    """Check receipt identities and source inventories before using either build."""
    manifest = PACKAGE / "baseline.json"
    require(digest(manifest) == BASELINE, "Unexpected v0.6.0 manifest")
    reference = json.loads(manifest.read_bytes())
    for name in (*ROOTS, "data", "config/libraries"):
        require((base / name).exists(), "Missing through-eleven dependency " + name)
    compiler = digest(agda)
    eleven = json.loads((base / "receipt.json").read_bytes())
    full = json.loads((thirteen / "receipt.json").read_bytes())
    require(compiler == reference["compiler_sha256"] == eleven["compiler_sha256"]
            == full["compiler_sha256"], "Use the same pinned Agda compiler as v0.6.0")
    require(eleven["status"] == "verified" and eleven["entry"] == "HigherStems",
            "Expected the verified through-eleven build")
    inventory = {n: v["sha256"] for n, v in eleven["modules"].items()}
    require(hashlib.sha256(json.dumps(inventory, sort_keys=True).encode()).hexdigest()
            == reference["base_sha256"], "Unexpected through-eleven module inventory")
    for n, h in inventory.items():
        require(digest(base / "extra" / (n + ".agda")) == h, "Changed dependency " + n)
    require(full["status"] == "verified" and full["entry"] == "AllThroughThirteen"
            and full["manifest_sha256"] == BASELINE,
            "Expected the full through-thirteen replay of v0.6.0 with --full")
    folder = thirteen / "src"
    require({p.name for p in folder.glob("*.agda")} == reference["modules"].keys(),
            "Unexpected through-thirteen module inventory")
    for filename, h in reference["modules"].items():
        path = folder / filename
        require(digest(path) == h, "Changed through-thirteen source " + filename)
        require(path.with_suffix(".agdai").is_file(), "Missing interface for " + filename)
    return compiler


@contextlib.contextmanager
def exclusive(path):
    if path is None:
        yield
        return
    with path.open("a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        yield


def pool(out):
    files = {p.relative_to(out).as_posix(): digest(p)
             for name in (*ROOTS, "data") for p in (out / name).rglob("*")
             if p.name.endswith((".agda", ".lagda.md", ".agda-lib"))
             and p.relative_to(out).as_posix() not in
             ("extra/CheckHigherStems.agda", "extra/CheckHigherStemsCached.agda")}
    return hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()


def stage_prerequisites(stems, taylor, out):
    """Reuse the stem tree, adding the Hopf invariant one sources from Taylor."""
    for folder in (*ROOTS, "data"):
        shutil.copytree(stems / folder, out / folder)
    for branch in ("cubical", "project", "shared/src"):
        root = taylor / branch
        for p in root.rglob("*.agda"):
            rel = p.relative_to(root)
            dest = out / ("cubical" if branch == "cubical" else "source") / rel
            if dest.exists():
                require(digest(p) == digest(dest), "Conflicting sources for " + str(rel))
                continue
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(p, dest)
            top = taylor / branch.split("/")[0]
            interface = top / "_build/2.9.0/agda" / p.relative_to(top).with_suffix(".agdai")
            if interface.exists():
                target = dest.with_suffix(".agdai")
                if branch == "cubical":
                    target = out / "cubical/_build/2.9.0/agda" / rel.with_suffix(".agdai")
                    target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(interface, target)
    require(pool(out) == POOL, "Unexpected combined source inventory")
    register_library(out)


def stage(out, thirteen, compiler):
    """Stage only sources from the extension and reuse pinned prerequisite interfaces."""
    files = {}
    locations = {}
    for folder in ("src", "statements"):
        dest = out / folder
        dest.mkdir(parents=True)
        paths = sorted((PACKAGE / folder).glob("*.agda"))
        if folder == "statements":
            paths.extend(REPO / n for n in ("Summary.agda", "Verification.agda"))
        for path in paths:
            name = path.stem
            require(name not in locations, "Duplicate module " + name)
            data = path.read_text()
            require(re.search(r"(?m)^module\s+" + re.escape(name) + r"\s+(?:where\b|\(|\{)", data),
                    "Unexpected module name " + name)
            require("--safe" in data.splitlines()[0] and "--cubical" in data.splitlines()[0],
                    "Expected safe cubical options for " + name)
            target = dest / path.name
            shutil.copyfile(path, target)
            locations[name] = target
            files[target.relative_to(out).as_posix()] = digest(target)
    recorded = json.loads((PACKAGE / "sources.json").read_bytes())
    require(recorded["compiler_sha256"] == compiler, "Unexpected compiler in the manifest")
    require(recorded["modules"] == files,
            "The through-twenty sources differ from the published manifest")
    for plan in ("batches.txt", "entrypoints.txt"):
        require(recorded[plan] == digest(PACKAGE / plan), "Changed " + plan)
    shared = out / "shared"
    shared.mkdir()
    baseline = thirteen / "src"
    require({p.stem for p in baseline.glob("*.agda")} & set(locations) ==
            {"KappaSeparation", "SigmaIndivisible"}, "Unexpected name overlap with v0.6.0")
    for path in sorted(baseline.glob("*.agda")):
        if path.stem not in SUPERSEDED:
            shutil.copy2(path, shared / path.name)
            interface = path.with_suffix(".agdai")
            shutil.copy2(interface, shared / interface.name)
    return files, locations


def run_batch(agda, out, env, name, entries, locations, lock, rts):
    """One Agda process per group of imports to bound peak resident memory."""
    if len(entries) == 1:
        target = locations[entries[0]]
    else:
        target = out / "checks" / (name + ".agda")
        target.write_text("{-# OPTIONS --safe --cubical --guardedness #-}\nmodule " +
                          name + " where\n" + "".join("import " + x + "\n" for x in entries))
    roots = [out / d for d in ("src", "statements", "shared", "checks")]
    roots.extend(out / d for d in ROOTS)
    if name == "Summary":
        roots = [out / "statements", out / "cubical"]
    cmd = [str(agda), *FLAGS, "--trace-imports=3", "--library-file=" + str(out / "config/libraries"),
           *(v for r in roots for v in ("-i", str(r))),
           str(target), "+RTS", *rts, "-RTS"]
    log = out / (name + ".log")
    with exclusive(lock), log.open("wb") as stream:
        print("Checking", name, " ".join(entries), flush=True)
        started = time.monotonic()
        proc = subprocess.Popen(cmd, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
        _, code, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(code)
        seconds = round(time.monotonic() - started, 3)
    require(proc.returncode == 0, f"Agda exited with {proc.returncode}. See {log}")
    text = log.read_text(errors="replace")
    checked = re.findall(r"(?m)^\s*Checking ([^ ]+) \(" + re.escape(str(out)) +
                         r"/(?:src|statements)/", text)
    warnings = [l for l in text.splitlines() if "warning:" in l]
    local = [str(out / p) + "/" for p in ("src", "statements", "checks")]
    local_warnings = [line for line in warnings if any(p in line for p in local)]
    if local_warnings:
        print(f"Review {len(local_warnings)} warning lines in {name}.log", flush=True)

    def counter(label):
        match = re.search(r"([0-9,]+) bytes " + label, text)
        return int(match.group(1).replace(",", "")) if match else None

    # Count the modules actually visited by Agda. Computing the transitive
    # reduction of this graph would retain large sets during the last check.
    nodes = set(re.findall(r"(?m)^[ \t]*(?:Checking|Loading) +([^ ]+) \(", text))
    # These are built-in with the pinned compiler and --cubical, before tracing begins.
    nodes.update(("Agda.Primitive", "Agda.Primitive.Cubical"))
    require(set(entries) <= nodes, "Incomplete import trace for " + name)
    if name == "Summary":
        allowed = {"Summary", "SphereClassification"}
        require(all(n in allowed or n.startswith(("Cubical.", "Agda.")) for n in nodes),
                "Unexpected project import in the statements")
    metrics = dict(entries=entries, dependency_nodes=len(nodes) - 1,
                   elapsed_seconds=seconds, peak_rss_KiB=usage.ru_maxrss,
                   cpu_seconds=round(usage.ru_utime + usage.ru_stime, 3),
                   allocated_bytes=counter("allocated in the heap"),
                   max_residency_bytes=counter("maximum residency"),
                   checked=len(checked), local_warning_lines=len(local_warnings),
                   dependency_warning_lines=len(warnings) - len(local_warnings))
    print(name, metrics, flush=True)
    return metrics, checked


def environment(out):
    env = dict(os.environ, XDG_DATA_HOME=str(out / "data"), AGDA_DIR=str(out / "config"))
    for key in ("Agda_datadir", "AGDA_DATA", "AGDA_DATADIR", "GHCRTS"):
        env.pop(key, None)
    return env


def register_library(out):
    (out / "config").mkdir()
    (out / "config/libraries").write_text(str(out / "cubical/cubical.agda-lib") + "\n")


def runtime(heap):
    # Compact throughout large imports. The isolated table has much less live data.
    gc = ["-F1.15", "-A16M", "-c"] if heap > 4096 else ["-F1.4", "-A32M", "-c20"]
    return ["-N1", *gc, f"-M{heap}M", "-s"]


def check_table(agda, out, env, locations, lock, rts):
    """Check the table and Summary together using only Cubical and Agda."""
    metrics, checked = run_batch(agda, out, env, "Summary", ["SphereClassification"],
                                 locations, lock, rts)
    require(set(checked) == {"Summary", "SphereClassification"}, "Incomplete statement check")
    return metrics, checked


def table_only(agda, archive, out, lock, heap):
    """Check only the two statement files against a fresh copy of the pinned Cubical library."""
    require(not out.exists(), "Use a fresh output directory")
    manifest = json.loads((PACKAGE / "sources.json").read_bytes())
    require(digest(agda) == manifest["compiler_sha256"], "Unexpected Agda compiler")
    release = json.loads((REPO / "stable-stems/release.json").read_bytes())
    require(digest(archive) == release["archive_sha256"], "Unexpected stable-stems-source.zip")

    (out / "statements").mkdir(parents=True)
    (out / "data").mkdir()
    locations = {}
    for src in (REPO / "Summary.agda", PACKAGE / "statements/SphereClassification.agda"):
        rel = "statements/" + src.name
        require(digest(src) == manifest["modules"][rel], "Changed statement " + src.name)
        locations[src.stem] = out / rel
        shutil.copyfile(src, out / rel)

    with zipfile.ZipFile(archive) as source:
        for name in source.namelist():
            if name.startswith("cubical/") and not name.endswith(".agdai"):
                source.extract(name, out)
    register_library(out)
    rts = runtime(heap)
    stats, _ = check_table(agda, out, environment(out), locations, lock, rts)
    report = dict(entry="StatementsOnly", compiler_sha256=manifest["compiler_sha256"],
                  archive_sha256=release["archive_sha256"], flags=FLAGS, runtime=rts,
                  modules={n: digest(p) for n, p in locations.items()}, metrics=stats)
    (out / "table.json").write_text(json.dumps(report, indent=2) + "\n")
    print("Checked the statements and table computations. The witnesses require the full replay.")


def check(base, thirteen, taylor, agda, out, compiler, lock, heap):
    require(not out.exists(), "Use a fresh output directory")
    for d in (base, thirteen, taylor, PACKAGE):
        require(not out.is_relative_to(d), "Output must be outside the input directories")
    t = json.loads((taylor / "receipt.json").read_bytes())
    require(t["status"] == "verified" and t["entry"] == "SphereLaws"
            and t["compiler_sha256"] == compiler, "Expected the verified Taylor build")
    print("Checking the shared sources", flush=True)
    stage_prerequisites(base, taylor, out)
    files, locations = stage(out, thirteen, compiler)
    (out / "checks").mkdir()
    env = environment(out)
    batches = [line.split() for line in (PACKAGE / "batches.txt").read_text().splitlines()
               if line.strip() and not line.startswith("#")]
    targets = set().union(*map(set, batches))
    require(targets <= locations.keys(), "Unknown replay roots " + str(targets - locations.keys()))
    required = {Path(p).stem for p in (PACKAGE / "entrypoints.txt").read_text().splitlines()}
    require(required <= targets, "Unscheduled replay roots " + str(required - targets))
    rts = runtime(heap)
    stats, checked = check_table(agda, out, env, locations, lock, rts)
    metrics = {"Summary": stats}
    for i, entries in enumerate(batches, 1):
        name = "Batch%02d" % i
        metrics[name], group = run_batch(agda, out, env, name, entries, locations, lock, rts)
        checked.extend(group)
        (out / "batches.json").write_text(json.dumps(metrics, indent=2) + "\n")
    for n, p in locations.items():
        require(p.with_suffix(".agdai").is_file(), "Missing checked interface for " + n)
        require(files[p.relative_to(out).as_posix()] == digest(p), "Changed source " + n)
    missing = locations.keys() - set(checked)
    require(not missing, "Missing source checks " + str(sorted(missing)))
    elapsed = round(sum(m["elapsed_seconds"] for m in metrics.values()), 3)
    peak = max(m["peak_rss_KiB"] for m in metrics.values())
    receipt = dict(status="verified", entry="ThroughTwenty", entries=metrics,
                   base="through-eleven, full through-thirteen, Taylor",
                   dependency_sources_sha256=POOL, manifest_sha256=digest(PACKAGE / "sources.json"),
                   baseline_sha256=BASELINE, compiler_sha256=compiler, flags=FLAGS, runtime=rts,
                   modules=files, replaced=sorted(SUPERSEDED),
                   supplement_modules=len(files), repeated_checks=len(checked) - len(files),
                   lines=sum(len(p.read_text().splitlines()) for p in locations.values()),
                   source_bytes=sum(p.stat().st_size for p in locations.values()),
                   interface_bytes=sum(p.with_suffix(".agdai").stat().st_size for p in locations.values()),
                   allocated_bytes=sum(m["allocated_bytes"] or 0 for m in metrics.values()),
                   cpu_seconds=round(sum(m["cpu_seconds"] for m in metrics.values()), 3),
                   max_residency_bytes=max(m["max_residency_bytes"] or 0 for m in metrics.values()),
                   elapsed_seconds=elapsed, peak_rss_KiB=peak)
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Checked {len(files)} modules in {elapsed} s, peak {peak} KiB", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    compiler = parser.add_mutually_exclusive_group(required=True)
    compiler.add_argument("--runtime", type=Path, help="directory with the pinned agda and data/")
    compiler.add_argument("--agda", type=Path, help="path to the pinned Agda executable")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--table-only", metavar="ARCHIVE", type=Path,
                      help="check the statements with Cubical from stable-stems-source.zip")
    mode.add_argument("--stems", "--base", type=Path, help="through-eleven replay directory")
    parser.add_argument("--thirteen", type=Path, help="full through-thirteen replay directory")
    parser.add_argument("--taylor", type=Path, help="verified Taylor build")
    parser.add_argument("--output", required=True, type=Path, help="fresh build and log directory")
    parser.add_argument("--lock", type=Path, help="optional shared lock for concurrent checks")
    parser.add_argument("--heap-mib", type=int,
                        help=f"Agda heap cap in MiB (default {HEAP}, 4096 for --table-only)")
    args = parser.parse_args()
    if args.heap_mib is not None and args.heap_mib <= 0:
        parser.error("--heap-mib must be positive")
    agda = (args.agda or args.runtime / "agda").resolve()
    out = args.output.resolve()
    if args.table_only:
        if args.thirteen or args.taylor:
            parser.error("--table-only takes no prerequisite builds")
        table_only(agda, args.table_only, out, args.lock, args.heap_mib or 4096)
        return
    if not args.thirteen or not args.taylor:
        parser.error("the full replay requires --stems, --thirteen and --taylor")
    base, thirteen = args.stems.resolve(), args.thirteen.resolve()
    pinned = dependencies(base, thirteen, agda)
    check(base, thirteen, args.taylor.resolve(), agda, out, pinned, args.lock, args.heap_mib or HEAP)


if __name__ == "__main__":
    main()
