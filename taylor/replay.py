"""Verify the Taylor supplement against the source tree in this checkout."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
# SHA-256 of the sorted source maps in the verified development.
# INPUTS includes library flags. INVENTORY includes the imported primitives.
INPUTS = "38c002860230ec99093fcc135ce07cb8b2fee93b4598202ce3f8e97622a222de"
INVENTORY = "202936c02d4c1266d6c1f39064d948654df6084548ca52ba9a0ad1f86bd3d9e9"
LAYOUT = "ce6bfd09e830cc3cd86f2091b85488a13439e8dd0e8a78f19a25b27a5976af06"
COMPILER = "bc92eacf772bb0a937aff5650c5ce0d12bd1c603716fb129be157e4f0e9c1b49"
LOCAL = ("Taylor", "TaylorSphere", "WhiteheadDegrees", "SquareOrder", "SphereLaws")
STEMS = ("JoinDegree", "StableStems.ReflectionTorsion", "StableStems.JoinSwap",
         "HopfKernel.JamesStage", "HopfKernel.WhiteheadSquare", "StemSeven.JamesJoin",
         "SyntheticGeometry.BS3.Polar.JoinMaps", "SyntheticGeometry.BS3.Selected.JoinAssociatorNaturality")
HIO = ("HopfInvariantOne.Continuation.SphericalHopfInvariantOne",
       "HopfInvariantOne.Continuation.SphericalDimensionReadback")
ROOTS = ("local", "source", "cubical", "project", "shared/src")
PRIM = "data/agda/2.9.0/lib/prim"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def digest(mapping):
    return hashlib.sha256(json.dumps(mapping, sort_keys=True).encode()).hexdigest()


def read_inputs(repo):
    """Assemble the common grid, H-space and stable stem source pool."""
    inputs = {}

    def put(rel, raw):
        if rel in inputs:
            require(inputs[rel] == raw, "Conflicting sources for " + rel)
        inputs[rel] = raw

    for src, dst in (("grid/hopf-invariant-one/project", "project"),
                     ("grid/hopf-invariant-one/cubical", "cubical"),
                     ("grid/shared", "shared")):
        base = repo / src
        for p in base.rglob("*"):
            if p.suffix in (".agda", ".agda-lib") and p.is_file():
                put(dst + "/" + p.relative_to(base).as_posix(), p.read_bytes())

    layout = repo / "stable-stems/release.json"
    require(sha(layout) == LAYOUT, "Unexpected stable stem layout")
    required = {"source/" + n.replace(".", "/") + ".agda" for n in STEMS}
    for dest, (src, expected) in json.loads(layout.read_bytes())["files"].items():
        if dest.startswith("cubical/") or dest in required:
            raw = (repo / src).read_bytes()
            require(hashlib.sha256(raw).hexdigest() == expected, src)
            put(dest, raw)
    for n in LOCAL:
        put("local/" + n + ".agda", (HERE / (n + ".agda")).read_bytes())

    hashes = {k: hashlib.sha256(v).hexdigest() for k, v in inputs.items()}
    require(digest(hashes) == INPUTS, "Source or library flag mismatch")
    return inputs


def stage(root, inputs):
    for rel, raw in inputs.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(raw)


def sources(root):
    paths = {}
    for branch in (*ROOTS, PRIM):
        for p in (root/branch).rglob("*.agda"):
            n = ".".join(p.relative_to(root/branch).with_suffix("").parts)
            require(n not in paths, "Duplicate module " + n)
            paths[n] = p
    return paths


def seed(root, cache, paths):
    # Only use a trusted build. Never copy a local proof interface.
    donor = json.loads((cache / "receipt.json").read_bytes())
    require(donor["status"] == "verified" and donor["entry"] == "SphereLaws"
            and donor["compiler_sha256"] == COMPILER
            and donor["source_inventory_sha256"] == INVENTORY,
            "Use a trusted Taylor build of this source inventory")
    count = 0
    for n, p in paths.items():
        rel = p.relative_to(root)
        lib = rel.parts[0]
        if lib not in ("cubical", "project", "shared") or n in HIO:
            continue
        old = cache/rel
        require(old.exists() and sha(old) == sha(p), "Cache source mismatch for " + n)
        rel_i = (Path(lib)/"_build/2.9.0/agda"/rel.relative_to(lib)).with_suffix(".agdai")
        if (cache/rel_i).is_file():
            (root/rel_i).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(cache/rel_i, root/rel_i)
            count += 1
    return count


def run(args):
    inputs = read_inputs(args.repo.resolve())
    if args.verify_sources:
        print("Verified", len(inputs), "source and library files")
        return
    root, runtime = args.output.resolve(), args.runtime.resolve()
    if args.reuse:
        require(not root.is_relative_to(args.reuse.resolve()), "Use an output outside the earlier build")
    agda = runtime/"agda"
    require(sha(agda) == COMPILER, "Agda compiler pin mismatch")
    root.mkdir(parents=True, exist_ok=False)
    stage(root, inputs)
    shutil.copytree(runtime/"data", root/"data", ignore=shutil.ignore_patterns("_build", "*.agdai"))
    cfg = root/"config"
    cfg.mkdir()
    libs = ["cubical/cubical.agda-lib", "project/hopf-invariant-one.agda-lib",
            "shared/synthetic-hopf-shared.agda-lib"]
    (cfg/"libraries").write_text("".join(str(root/p)+"\n" for p in libs))
    paths = sources(root)
    require(set(LOCAL+STEMS+HIO) <= paths.keys(), "Missing required modules")
    require(not any(root.rglob("*.agdai")), "Unexpected interfaces")
    count = seed(root, args.reuse.resolve(), paths) if args.reuse else 0
    env = dict(os.environ, XDG_DATA_HOME=str(root/"data"), AGDA_DIR=str(cfg))
    for k in ("Agda_datadir", "AGDA_DATA", "AGDA_DATADIR", "GHCRTS"):
        env.pop(k, None)
    data = subprocess.check_output([agda, "--print-agda-data-dir"], cwd=root, env=env, text=True)
    require(Path(data.strip()).resolve() == (root/PRIM).parent.parent, "Wrong data directory")
    cmd = [str(agda), "--safe", "--guardedness", "--no-default-libraries",
           "--library-file="+str(cfg/"libraries")]
    for inc in ROOTS:
        cmd.extend(["-i", inc])
    cmd.extend(["--dependency-graph=proof.dot", "local/SphereLaws.agda",
                "+RTS", "-N1", "-c", "-A48M", "-F2", "-M"+str(args.heap)+"M", "-s", "-RTS"])
    print("Checking SphereLaws with", count, "initial interfaces", flush=True)
    log = root/"check.log"
    start = time.monotonic()
    with log.open("wb") as out:
        subprocess.run(cmd, check=True, cwd=root, env=env, stdout=out, stderr=subprocess.STDOUT)
    elapsed = time.monotonic()-start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    text = log.read_text()
    fresh = set(re.findall(r"^\s*Checking ([^ ]+) \(", text, re.M))
    modules = set(re.findall(r'\[label="([^"]+)"\]', (root/"proof.dot").read_text()))
    require(modules <= paths.keys(), "Unrecognized dependency " + str(modules-paths.keys()))
    require(set(LOCAL+STEMS+HIO) <= fresh <= modules, "Incomplete fresh check")
    # Agda loads its two primitive modules before it starts logging checks.
    bootstrap = {"Agda.Primitive", "Agda.Primitive.Cubical"}
    require(count or modules-fresh <= bootstrap, "Incomplete cold check")
    manifest = {n:sha(paths[n]) for n in sorted(modules)}
    require(digest(manifest) == INVENTORY, "Dependency graph or imported sources changed")
    warnings = set(re.findall(r"^.*?/([^/\n]+\.agda:[\d.\-]+):\s+warning: -W\[no\](\w+)", text, re.M))
    own = [w for w in warnings if w[0].split(".")[0] in LOCAL]
    require(not own, "New source warnings " + str(own))
    def size(name):
        return int(re.search(r"([\d,]+) bytes "+name, text)[1].replace(",",""))
    result = dict(status="verified", entry="SphereLaws", compiler_sha256=COMPILER,
                  input_pool_sha256=INPUTS, initial_interfaces=count, checked_modules=len(modules),
                  fresh_modules=len(fresh), fresh_outside_primitives=sorted(n for n in fresh if not n.startswith("Agda.")),
                  local_sha256={n:manifest[n] for n in LOCAL}, local_warnings=own,
                  upstream_warning_locations_by_file_and_span=dict(Counter(kind for _,kind in sorted(warnings))),
                  source_inventory_sha256=digest(manifest),
                  elapsed_seconds=round(elapsed,3), peak_rss_kib=usage.ru_maxrss,
                  allocated_bytes=size("allocated in the heap"), maximum_residency_bytes=size("maximum residency"),
                  local_interface_bytes=sum((root/"local"/(n+".agdai")).stat().st_size for n in LOCAL))
    for name,obj in [("receipt",result), ("manifest",manifest)]:
        (root/(name+".json")).write_text(json.dumps(obj,indent=2,ensure_ascii=False)+"\n")
    print("Verified",len(modules),"modules in",result["elapsed_seconds"],"seconds")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=HERE.parent, help="repository root")
    parser.add_argument("--verify-sources", action="store_true", help="check the source pool without Agda")
    parser.add_argument("output", type=Path, nargs="?", help="new directory on a native Linux filesystem")
    parser.add_argument("--runtime", type=Path, help="directory containing agda and data/")
    parser.add_argument("--heap", type=int, default=15360, help="GHC heap cap in MiB")
    parser.add_argument("--reuse", type=Path, help="trusted earlier build with matching dependency sources")
    args = parser.parse_args()
    if args.verify_sources:
        if args.output or args.reuse:
            parser.error("--verify-sources does not create or reuse a build")
    elif not args.output or not args.runtime:
        parser.error("provide output and --runtime, or use --verify-sources")
    run(args)
