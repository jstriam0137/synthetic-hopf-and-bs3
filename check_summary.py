"""Check the two root modules using trusted, verified dependency builds on Linux."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
COMPILER = "bc92eacf772bb0a937aff5650c5ce0d12bd1c603716fb129be157e4f0e9c1b49"
POOL = "0478733239dcc541b1d1ab16a08314495c4c574161400d1beb56d26dc3c84029"
EXTENSION = "f24e846b5483d170744a9b2b63096dfcce83217e09248319acfd32846c7cf7e1"
ROOTS = ("extra", "local", "client", "source", "cubical", "data")


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def stage_extension(build, out):
    manifest = HERE / "stable-stems/through-thirteen/sources.json"
    require(sha(manifest) == EXTENSION, "Unexpected extension manifest")
    sources = json.loads(manifest.read_bytes())
    receipt = json.loads((build / "receipt.json").read_bytes())
    require(receipt["status"] == "verified" and receipt["compiler_sha256"] == COMPILER
            and receipt["entry"] in ("ThroughThirteen", "AllThroughThirteen")
            and receipt["manifest_sha256"] == EXTENSION, "Expected verified through-thirteen build")
    (out / "extension").mkdir()
    for name in sources["core"]:
        src = build / "src" / name
        require(sha(src) == sources["modules"][name] == sha(manifest.parent / "src" / name),
                "Changed extension source " + name)
        dest = out / "extension" / name
        shutil.copy2(src, dest)
        shutil.copy2(src.with_suffix(".agdai"), dest.with_suffix(".agdai"))


def stage(stems, taylor, out):
    """Reuse the stem tree, adding the Hopf invariant one sources from Taylor."""
    for folder in ROOTS:
        shutil.copytree(stems / folder, out / folder)
    for branch in ("cubical", "project", "shared/src"):
        root = taylor / branch
        for p in root.rglob("*.agda"):
            rel = p.relative_to(root)
            dest = out / ("cubical" if branch == "cubical" else "source") / rel
            if dest.exists():
                require(sha(p) == sha(dest), "Conflicting sources for " + str(rel))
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
    files = {p.relative_to(out).as_posix(): sha(p) for p in out.rglob("*")
             if p.name.endswith((".agda", ".lagda.md", ".agda-lib"))
             and p.relative_to(out).as_posix() not in
             ("extra/CheckHigherStems.agda", "extra/CheckHigherStemsCached.agda")}
    digest = hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()
    require(digest == POOL, "Unexpected combined source inventory " + digest)
    (out / "config").mkdir()
    (out / "config/libraries").write_text(str(out / "cubical/cubical.agda-lib") + "\n")
    (out / "statements").mkdir()
    for name in ("Summary.agda", "Verification.agda"):
        shutil.copyfile(HERE / name, out / "statements" / name)


def check(name, agda, out, env):
    src = out / "statements" / (name + ".agda")
    dot = out / (name + ".dot")
    log = out / (name + ".log")
    cmd = [str(agda), "--safe", "--guardedness", "--no-default-libraries",
           "--library-file=" + str(out / "config/libraries"), "-i", "statements"]
    if name == "Verification":
        cmd.extend(["-i", "extension"])
    for folder in ROOTS[:-1]:
        cmd.extend(["-i", folder])
    cmd.extend(["--dependency-graph=" + str(dot), str(src), "+RTS", "-N1",
                "-F1.22", "-A32M", "-c", "-M20000M", "-s", "-RTS"])
    print("Checking", name, flush=True)
    start = time.monotonic()
    with log.open("wb") as stream:
        proc = subprocess.Popen(cmd, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
        _, code, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(code)
    elapsed = time.monotonic() - start
    require(proc.returncode == 0, "Agda failed, see " + str(log))
    text = log.read_text()
    nodes = set(re.findall(r'm\d+\[label="([^"]+)"\]', dot.read_text()))
    require(name in nodes and "Summary" in nodes, "Unexpected dependency graph")
    if name == "Summary":
        require(all(n == name or n.startswith(("Cubical.", "Agda.")) for n in nodes),
                "Project dependency in summary")
    else:
        require({"HigherStems", "RimProjection", "ChosenCharts", "TwelfthSummary",
                 "ThirteenComplete", "ThirteenBottomComplete", "ThirteenOctonionic"} <= nodes,
                "Missing stem calculations")
    require(not any("/statements/" in l and "warning:" in l for l in text.splitlines()),
            "Local warning, see " + str(log))
    return dict(sha256=sha(src), dependency_nodes=len(nodes) - 1,
                elapsed_seconds=round(elapsed, 3),
                peak_rss_kib=usage.ru_maxrss,
                freshly_checked=re.findall(r"^\s*Checking (\S+) \(", text, re.M))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("runtime", "stems", "thirteen", "taylor", "output"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    agda = args.runtime.resolve() / "agda"
    require(sha(agda) == COMPILER, "Agda executable mismatch")
    out = args.output.resolve()
    for path, entry in [(args.stems, "HigherStems"), (args.taylor, "SphereLaws")]:
        result = json.loads((path / "receipt.json").read_bytes())
        require(result["status"] == "verified" and result["entry"] == entry
                and result["compiler_sha256"] == COMPILER, "Expected verified " + entry)
        require(not out.is_relative_to(path.resolve()), "Output must be outside the inputs")
    require(not out.is_relative_to(args.thirteen.resolve()), "Output must be outside the inputs")
    out.mkdir(parents=True, exist_ok=False)
    stage(args.stems.resolve(), args.taylor.resolve(), out)
    stage_extension(args.thirteen.resolve(), out)
    env = dict(os.environ, XDG_DATA_HOME=str(out / "data"), AGDA_DIR=str(out / "config"))
    for key in ("Agda_datadir", "AGDA_DATA", "AGDA_DATADIR", "GHCRTS"):
        env.pop(key, None)
    checks = {name: check(name, agda, out, env) for name in ("Summary", "Verification")}
    report = dict(status="verified", compiler_sha256=COMPILER,
                  dependency_sources_sha256=POOL, extension_manifest_sha256=EXTENSION, checks=checks)
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
