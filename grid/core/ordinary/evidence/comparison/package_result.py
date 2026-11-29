"""Bind both tested source packages to the three completed laptop receipts."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_json(path):
    return json.loads(path.read_bytes())

def archive(path, contents):
    expected = {n:sha(data) for n,data in contents.items()}
    packed = dict(contents)
    packed["MEMBER-SHA256.json"] = (json.dumps(expected, indent=2, sort_keys=True)+"\n").encode()
    with ZipFile(path, "x", compression=ZIP_DEFLATED, compresslevel=6) as stream:
        for name,data in sorted(packed.items()):
            stream.writestr(name, data)
    with ZipFile(path) as stream:
        if sorted(stream.namelist()) != sorted(packed) or stream.testzip() is not None:
            raise ValueError("Archive member inventory or CRC differs")
        for name,data in packed.items():
            if sha(stream.read(name)) != sha(data):
                raise ValueError("Archive reread failed: "+name)
    return {"sha256":sha(path.read_bytes()),"members":len(packed),"bytes":path.stat().st_size}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    run, output = args.run.resolve(strict=True), args.output.resolve()
    here = Path(__file__).resolve().parent
    state = read_json(run/"state.json")
    if state.get("status") != "passed" or state.get("retained_acceptance") != "passed":
        raise ValueError("Both terminal acceptances are required")
    retained_path = run/"retained-receipt.json"
    core_path = run/"core-evidence/receipt.json"
    manuscript_path = run/"manuscript/receipt.json"
    retained,core,manuscript = map(read_json,(retained_path,core_path,manuscript_path))
    fingerprints = {k:sha(f.read_bytes()) for k,f in
                    [("core",core_path),("manuscript",manuscript_path),("retained",retained_path)]}
    if any(state[k+"_receipt_sha256"] != v for k,v in fingerprints.items()):
        raise ValueError("Receipt digests in live state disagree")
    if (retained["core_receipt_sha256"], retained["manuscript_receipt_sha256"], manuscript["core_receipt_sha256"]) != (
            fingerprints["core"],fingerprints["manuscript"],fingerprints["core"]):
        raise ValueError("Manuscript and continuous-clock report disagree")
    stage = Path(state["native_staging"])
    input_file = run/"input-hashes.json"
    if state["input_hashes_sha256"] != sha(input_file.read_bytes()):
        raise ValueError("Original source/control input digest mismatch")
    inputs = read_json(input_file)
    sources = {}
    for scope,entries in inputs.items():
        for name,digest in entries.items():
            f = stage/scope/name
            data = f.read_bytes()
            if sha(data) != digest or f.suffix in {".vo",".vos",".vok",".vio",".agdai"}:
                raise ValueError("Changed or compiled source input: "+str(f))
            sources[("rocq" if scope=="core" else scope)+"/"+name] = data
    runner = stage/"build_with_manuscript.py"
    if sha(runner.read_bytes()) != state["runner_sha256"]:
        raise ValueError("Continuous-clock runner changed")
    sources[runner.name] = runner.read_bytes()
    baseline = read_json(here/"baseline.json")
    original = Path(baseline["release"])
    if sha(original.read_bytes()) != baseline["archive_sha256"]:
        raise ValueError("Baseline release changed")
    with ZipFile(original) as z:
        for n in ("LICENSE","THIRD-PARTY-NOTICES.md","docs/API.md","docs/FOUNDATIONS.md","docs/MANUSCRIPT.md"):
            sources[n] = z.read("uniform-hopf/"+n)
    produced = {}
    core_sources = read_json(stage/"core/proofs.json")
    core_objs = read_json(run/"core-evidence/kernel-closure.json")
    addon_sources = read_json(run/"manuscript/all-proof-sources.json")
    addon_objs = read_json(run/"manuscript/kernel-closure.json")
    for source_names,obj_names,tree in (
            (core_sources,core_objs,Path(state["core_dir"])),
            (addon_sources,addon_objs,Path(state["retained_dir"])/"manuscript/work")):
        if set(source_names) != set(obj_names):
            raise ValueError("Final kernel source/object closure mismatch")
        for n,digest in source_names.items():
            if sha((tree/n).read_bytes()) != digest or sha((tree/n).with_suffix(".vo").read_bytes()) != obj_names[n]:
                raise ValueError("Fresh proof source/object mismatch: "+n)
    if len(core_objs) != 375 or len(addon_objs) != 401 or manuscript["additional_modules"] != 26:
        raise ValueError("Unexpected checked scope")
    sources["README.md"] = ("""# Ordinary synthetic Hopf constructions

The four public declarations use the same finite carrier construction and Hopf assembly.
The supplementary manuscript interfaces cover chart transport, quaternionic
associativity through 8-truncation, several octonionic laws, and additive
integral cohomology of the projective attachment. Their precise statements
and limits appear in the two component guides. [Rocq](rocq/README.md) · [Manuscript](manuscript/README.md) · [Producers](rocq/PRODUCERS.md)

## Reproduction

Use the pinned Rocq 9.0.1 executable and Python 3.10 or newer in Linux or WSL.
The work parent must exist. Both commands create a fresh workspace. The first
includes the original manuscript supplement on one clock.

```sh
mkdir -p runs
export ROCQ=/absolute/path/to/the/pinned/bin/rocq
python3 build_with_manuscript.py rocq manuscript --work-parent runs --jobs 6
```

The comparable four-case core command is `python3 rocq/build.py --work-parent runs --jobs 6`.
The compiler installation is excluded. All library and project proof dependencies
are supplied as source. The core client and all 26 additional proof sources are
included. [Core pins](rocq/toolchain-pins.json) · [Compiler hashes](rocq/compiler-pins.json) · [License](LICENSE) · [Credits](THIRD-PARTY-NOTICES.md)

The API, foundations and manuscript documents are the original shared library guides.
Their Cubical links refer to the separately distributed companion library.
[Selected results and timings](STATUS.md)
""").encode()
    status = ("# Source and receipt binding\n\n"
              f"The four-case ordinary Rocq core passed in {core['seconds']:.3f} seconds for {len(core_objs)} modules. "
              f"The original manuscript extension and four-case core passed on one clock in {retained['seconds']:.3f} seconds for {len(addon_objs)} modules. "
              "Both builds used the same installed pinned compiler. The first stage started source-only and the extension reused its fresh core."
              "\n\n| Receipt | SHA-256 |\n|---|---|\n" +
              "".join(f"| {k} | `{v}` |\n" for k,v in fingerprints.items()) +
              "\nThe verified ZIP adds full logs, kernel closure hashes, assumption inventories, "
              "process-tree samples, host measurements and the comparison with the original baseline.\n")
    sources["STATUS.md"] = status.encode()
    evidence = {}
    excluded = {"evidence-hashes.json"}
    for f in sorted(run.rglob("*")):
        if not f.is_file():
            continue
        rel = f.relative_to(run)
        if rel.parts[:2]==("manuscript","work") or f.name in excluded:
            continue
        if f.suffix in {".vo",".vos",".vok",".vio",".agdai"}:
            raise ValueError("Object in evidence selection: "+str(rel))
        evidence["evidence/"+rel.as_posix()] = f.read_bytes()
    # Preserve the collector's complete output inventory, including the separately
    # retained native manuscript work tree. These hashes describe that full tree.
    evidence["evidence/collection-inventory.json"] = (run/"evidence-hashes.json").read_bytes()
    for name in ("baseline.json","style-and-dune.json","final_metrics.py","peak_timeline.py","package_result.py"):
        evidence["evidence/comparison/"+name] = (here/name).read_bytes()
    report = read_json(run/"core-comparison.json")
    if (not report["same_client_source"] or not report["same_endpoint_assumptions"] or not report["same_compiler_files"]
        or not report["same_kernel_context"] or report["optimized"]["receipt_sha256"] != fingerprints["core"]):
        raise ValueError("Published comparison is missing its original scope or compiler")
    old = Path(baseline["validated_tree"])/"logs"
    for name in ("receipt.json","kernel-closure.json","source-audit.json","external-HopfSpheresClient.log"):
        evidence["evidence/comparison/original/"+name] = (old/name).read_bytes()
    for directory in ("interface-comparisons/20261121T110330362727Z","server-experiments/20261121T104713172979Z"):
        for f in (here/directory).rglob("*"):
            if f.is_file() and f.suffix in {".log",".json",".v"}:
                evidence["evidence/comparison/"+f.relative_to(here).as_posix()] = f.read_bytes()
    output.mkdir(parents=True,exist_ok=False)
    for name,files in [("ordinary-hopf-and-manuscript-source.zip",sources),
                       ("ordinary-hopf-and-manuscript-verified.zip",{**sources,**evidence})]:
        produced[name] = archive(output/name, files)
    released = {"status":"passed","terminal_receipts_sha256":fingerprints,"archives":produced,
                "core_source_manifest_sha256":state["core_manifest_sha256"],
                "manuscript_manifest_sha256":state["manuscript_manifest_sha256"],
                "core_modules":len(core_objs),"retained_modules":len(addon_objs),
                "core_seconds":core["seconds"],"retained_seconds":retained["seconds"]}
    (output/"release.json").write_text(json.dumps(released,indent=2,sort_keys=True)+"\n")
    print(json.dumps(released,indent=2))

if __name__ == "__main__":
    main()
