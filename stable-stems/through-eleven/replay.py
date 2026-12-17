"""Check the tenth and eleventh stem results against a verified through-nine v0.4.0 build.

The source of the supplement lives in src/. All checks run in a fresh copy.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
PACKAGE = "bf529a4e4fab34bac7a866ade5f4d3a4bd5fb97c9d14f7056598220e38a580e4"
COMPILER = "bc92eacf772bb0a937aff5650c5ce0d12bd1c603716fb129be157e4f0e9c1b49"
ENTRY = "HigherStems"
BASE_HASHES = "2222472f91a24546e5aff1272c71321fa4f9b18ccfc073da5420a95fd9ebad49"
PRIMITIVE_HASHES = "c02f54834914f89308ad61280763785df3e43a85a5771a84c6a40efc2b9284cd"
PROFILES = {"reference": ["-F1.25", "-A8M"], "large-block": ["-F1.22", "-A32M"]}
ROOTS = ("client", "source", "cubical", "data", "local")
PRIM = "data/agda/2.9.0/lib/prim"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def inventory(digests):
    return hashlib.sha256(json.dumps(digests, sort_keys=True).encode()).hexdigest()


def stage(package, base, out, agda):
    require(sha(package) == PACKAGE, "Unexpected stable-stems source archive")
    require(sha(agda) == COMPILER, "Unexpected Agda executable")
    status = json.loads((base / "receipt.json").read_bytes())
    require(status["status"] == "verified" and status["package_sha256"] == PACKAGE
            and status["compiler_sha256"] == COMPILER and status["entry"] == "NinthStemPackage"
            and not status["audit_violations"], "Use a verified through-nine v0.4.0 build")
    original = {name: info["sha256"] for name, info in status["modules"].items()}
    require(inventory(original) == BASE_HASHES, "Unexpected through-nine source inventory")
    require(not out.is_relative_to(base), "Use a new directory outside the base build")
    out.mkdir(parents=True, exist_ok=False)
    for folder in ROOTS:
        shutil.copytree(base / folder, out / folder)
    (out / "config").mkdir()
    lib = out / "cubical/cubical.agda-lib"
    (out / "config/libraries").write_text(str(lib) + "\n")
    with zipfile.ZipFile(package) as z:
        require(lib.read_bytes() == z.read("cubical/cubical.agda-lib"), "Library flags changed")
        manifest = json.loads(z.read("sources.json"))
        paths = {n: out / v["path"] for n, v in manifest.items()}
        for name, info in manifest.items():
            require(sha(paths[name]) == info["sha256"], name)
    root = out / PRIM
    primitives = {".".join(p.relative_to(root).with_suffix("").parts): p
                  for p in root.rglob("*.agda")}
    require(inventory({n: sha(p) for n, p in primitives.items()}) == PRIMITIVE_HASHES,
            "Unexpected Agda primitives")
    paths.update(primitives)
    for name, digest in original.items():
        p = out / "local" / Path(*name.split(".")).with_suffix(".agda")
        require(sha(p) == digest and name not in paths, name)
        paths[name] = p
    local = out / "extra"
    local.mkdir()
    modules = {}
    source = HERE / "src"
    for src in sorted(source.rglob("*.agda")):
        rel = src.relative_to(source)
        name = ".".join(rel.with_suffix("").parts)
        require(name not in paths and name not in modules, f"Module collision: {name}")
        header = src.read_text().splitlines()[0].split()
        require("--safe" in header and "--cubical" in header, name)
        dest = local / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        modules[name] = Path(shutil.copyfile(src, dest))
    require(ENTRY in modules, "Missing main entry point")
    return paths, modules


def check(agda, out, name, imports, known, expected, profile):
    src = out / "extra" / (name + ".agda")
    src.write_text("{-# OPTIONS --safe --cubical --guardedness #-}\nmodule " + name
                   + " where\n" + "".join("import " + n + "\n" for n in imports))
    dot = out / (name + ".dot")
    log = out / (name + ".log")
    cmd = [str(agda), "--safe", "--guardedness", "--no-default-libraries",
           "--library-file=" + str(out / "config/libraries"), "-i", "extra", "-i", "local",
           "-i", "client", "-i", "source", "-i", "cubical", "--dependency-graph=" + str(dot),
           str(src), "+RTS", "-N1", *PROFILES[profile], "-c", "-M16400M", "-s", "-RTS"]
    env = dict(os.environ, XDG_DATA_HOME=str(out / "data"), AGDA_DIR=str(out / "config"))
    for key in ("Agda_datadir", "AGDA_DATA", "AGDA_DATADIR"):
        env.pop(key, None)
    print("Checking", name, flush=True)
    t = time.monotonic()
    with log.open("wb") as stream:
        proc = subprocess.Popen(cmd, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
        _, code, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(code)
    elapsed = time.monotonic() - t
    require(proc.returncode == 0, "Agda failed, see " + str(log))
    text = log.read_text()
    fresh = re.findall(r"^\s*Checking (\S+) \(", text, re.M)
    require(sorted(fresh) == sorted([*expected, name]), f"Unexpected rebuilds: {fresh}")
    nodes = set(re.findall(r'm\d+\[label="([^"]+)"\]', dot.read_text()))
    require(name in nodes and set(expected) <= nodes and nodes - {name} <= known.keys(),
            f"Unexpected dependency graph for {name}")
    local_warnings = [line for line in text.splitlines()
                      if "/extra/" in line and "warning:" in line]
    require(not local_warnings, str(local_warnings))
    return dict(elapsed_seconds=round(elapsed, 3),
                cpu_seconds=round(usage.ru_utime + usage.ru_stime, 3),
                peak_rss_kib=usage.ru_maxrss,
                allocated_bytes=int(re.search(r"([\d,]+) bytes allocated in the heap", text)[1]
                                    .replace(",", "")),
                dependency_nodes=len(nodes) - 1,
                fresh_proof_modules=len(fresh) - 1, local_warnings=local_warnings), nodes - {name}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("runtime", "package", "base", "output"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--profile", choices=PROFILES, default="large-block",
                        help="Agda runtime settings. Both profiles use one capability.")
    args = parser.parse_args()
    out, agda = args.output.resolve(), args.runtime.resolve() / "agda"
    paths, fresh = stage(args.package.resolve(), args.base.resolve(), out, agda)
    known = {**paths, **fresh}
    first, nodes = check(agda, out, "CheckHigherStems", [ENTRY], known, set(fresh), args.profile)
    require(fresh.keys() <= nodes, "Entry point misses supplement modules")
    warm, again = check(agda, out, "CheckHigherStemsCached", [ENTRY], known, {}, args.profile)
    require(nodes == again, "Dependency graph changed")
    sys.path.insert(0, str(args.package.resolve()) + "/tools")
    from source_audit import audit
    result = audit({n: known[n] for n in nodes}, out, out / PRIM)
    (out / "foundations.json").write_text(json.dumps(result, indent=2) + "\n")
    require(not result["violations"], str(result["violations"]))
    modules = {n: dict(sha256=sha(p), lines=len(p.read_text().splitlines()),
                       interface_bytes=p.with_suffix(".agdai").stat().st_size)
               for n, p in sorted(fresh.items())}
    report = dict(status="verified", entry=ENTRY, package_sha256=PACKAGE,
                  compiler_sha256=COMPILER, profile=args.profile, rts=PROFILES[args.profile],
                  cached=warm,
                  interface_bytes=sum(v["interface_bytes"] for v in modules.values()),
                  source_lines=sum(v["lines"] for v in modules.values()),
                  audit_violations=result["violations"], modules=modules)
    report["base_inventory_sha256"] = BASE_HASHES
    report["fresh_over_through_nine"] = first
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "modules"}, indent=2))


if __name__ == "__main__":
    main()
