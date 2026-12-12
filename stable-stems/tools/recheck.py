"""Recheck edits in a fresh directory using interfaces from a verified cold build."""
import argparse
from hashlib import sha256
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import time

from build import CHECK, COMPILER, sha
from parallel_stages import add_drivers
from sampling import save
from source_audit import audit

STEMS = Path(__file__).resolve().parents[1]
ROOT = STEMS.parent
DRIVER = "CheckLocalEdits"


def interface(path):
    if path.parts[0] == "cubical":
        path = Path("cubical/_build/2.9.0/agda") / path.relative_to("cubical")
    return path.with_suffix(".agdai")


def graph(path):
    raw = path.read_text()
    names = dict(re.findall(r'(m\d+)\[label="([^"]+)"\]', raw))
    reverse = defaultdict(set)
    for x, y in re.findall(r"(m\d+) -> (m\d+);", raw):
        reverse[names[y]].add(names[x])
    return set(names.values()), reverse


def affected(reverse, roots):
    invalid = set(roots)
    todo = list(invalid)
    while todo:
        n = todo.pop()
        for parent in reverse[n] - invalid:
            invalid.add(parent)
            todo.append(parent)
    return invalid


def main(args):
    started = time.monotonic()
    work = args.output.resolve()
    donor = args.base.resolve()
    if work.is_relative_to(donor) or work.is_relative_to(ROOT):
        raise ValueError("Choose a fresh output directory outside the repository and cold build.")
    agda = args.runtime.resolve() / "agda"
    release = json.loads((STEMS / "release.json").read_bytes())
    status = json.loads((donor / "status.json").read_bytes())
    assert status["status"] == "verified" and status["initial_interfaces"] == 0
    assert status["package_sha256"] == release["archive_sha256"]
    assert status["compiler_sha256"] == sha(agda) == COMPILER
    last, = [a for a in status["attempts"] if a["name"] == "CheckComplete"]
    base_dot = donor / "logs/CheckComplete.dot"
    assert sha(base_dot) == last["graph_sha256"]
    original, reverse = graph(base_dot)
    manifest = json.loads((STEMS / "sources.json").read_bytes())
    assert sha(STEMS / "sources.json") == release["files"]["sources.json"][1]
    assert set(manifest) <= original and DRIVER not in original
    assert sha(STEMS / "parallel.json") == release["files"]["parallel.json"][1]
    clients = json.loads((STEMS / "parallel.json").read_bytes())["Complete"]["imports"]
    missing = set(args.targets) - manifest.keys()
    if missing:
        raise ValueError(f"Unknown module(s): {sorted(missing)}")
    changes = {}
    files = {}
    for n, info in manifest.items():
        name, digest = release["files"][info["path"]]
        local = (ROOT / name).resolve()
        source = donor / info["path"]
        assert local.is_relative_to(ROOT) and sha(source) == digest == info["sha256"]
        files[n] = local.read_bytes()
        actual = sha256(files[n]).hexdigest()
        if actual != digest:
            changes[n] = actual
    invalid = affected(reverse, changes)
    affected_clients = [n for n in clients if n in invalid]
    requested = list(dict.fromkeys(args.targets or [*affected_clients, *changes]))
    if not requested:
        raise ValueError("No edits found. Give one or more module names to force a check.")
    # Even explicitly requested modules must be re-elaborated on a no-edit run.
    excluded = invalid | affected(reverse, requested)
    work.mkdir(parents=True, exist_ok=False)
    paths = {}
    for n, info in manifest.items():
        rel = Path(info["path"])
        assert rel.parts[0] in ("source", "client", "cubical")
        assert rel.parts[1:] == Path(*n.split(".")).with_suffix(".agda").parts
        paths[n] = p = work / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(files[n])
        if n not in excluded:
            cached = interface(rel)
            (work / cached).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(donor / cached, work / cached)
    lib = "cubical/cubical.agda-lib"
    assert sha(donor / lib) == release["files"][lib][1]
    shutil.copy2(donor / lib, work / lib)
    cfg = work / "config"
    cfg.mkdir()
    (cfg / "libraries").write_text(str(work / lib) + "\n")
    shutil.copytree(donor / "data", work / "data")
    env = dict(os.environ, XDG_DATA_HOME=str(work / "data"), AGDA_DIR=str(cfg))
    for k in ("Agda_datadir", "AGDA_DATA", "AGDA_DATADIR"):
        env.pop(k, None)
    root = Path(subprocess.check_output([agda, "--print-agda-data-dir"], text=True, env=env).strip())
    assert root.is_relative_to(work / "data")
    prim = root / "lib/prim"
    for p in prim.rglob("*.agda"):
        n = ".".join(p.relative_to(prim).with_suffix("").parts)
        assert sha(p) == status["primitive_hashes"][n]
        paths[n] = p
    add_drivers({"drivers": {DRIVER: requested}}, work, paths)
    log = work / "recheck.log"
    dot = work / "recheck.dot"
    cmd = [str(agda), "--safe", "--guardedness", "--profile=modules",
           "--no-default-libraries", "--library-file="+str(cfg / "libraries"),
           "-i", "client", "-i", "source", "-i", "cubical",
           "--dependency-graph="+str(dot), str(paths[DRIVER]), "+RTS",
           "-N1", "-F1.25", "-A8M", "-c", "-M16400M", "-s", "-RTS"]
    before = time.monotonic()
    print("Checking", ", ".join(requested), flush=True)
    with log.open("wb") as stream:
        r = subprocess.run(cmd, env=env, cwd=work, stdout=stream, stderr=subprocess.STDOUT)
    end = time.monotonic()
    if r.returncode:
        raise RuntimeError(f"Agda exited {r.returncode}. See {log}")
    nodes, _ = graph(dot)
    checks = CHECK.findall(log.read_text())
    assert nodes <= paths.keys() and set(requested) <= nodes
    assert all(paths[n] == Path(p) for n, p in checks)
    fresh = {n for n, _ in checks} - {DRIVER}
    assert set(requested) <= fresh and (nodes & excluded & manifest.keys()) <= fresh
    assert all(paths[n].read_bytes() == files[n] for n in nodes & manifest.keys())
    audit_result = audit({n: paths[n] for n in nodes}, work, prim)
    save(work / "foundations.json", audit_result)
    assert not audit_result["violations"]
    summary = dict(status="verified", mode="incremental", base_sha256=release["archive_sha256"],
                   compiler_sha256=COMPILER, command=cmd, edits=changes, targets=requested,
                   affected_clients=affected_clients, unchecked_edits=sorted(changes.keys()-nodes),
                   unchecked_affected_clients=sorted(set(affected_clients)-nodes), fresh=sorted(fresh),
                   graph_nodes=len(nodes), compiler_seconds=end-before, elapsed_seconds=time.monotonic()-started,
                   peak_compiler_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
                   log_sha256=sha(log), graph_sha256=sha(dot), audit_sha256=sha(work/"foundations.json"))
    save(work / "recheck.json", summary)
    print(f"Verified {len(fresh)} modules from source in {end-before:.2f} compiler seconds.")
    if summary["unchecked_edits"] or summary["unchecked_affected_clients"]:
        print("This targeted run has limited scope. See unchecked_edits and unchecked_affected_clients in recheck.json.")


if __name__ == "__main__":
    assert __debug__, "Run without python -O"
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--base", required=True, type=Path, help="Verified fast.py output directory")
    p.add_argument("--runtime", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    p.add_argument("targets", nargs="*", help="Module names. Default: edited modules and affected clients")
    main(p.parse_args())
