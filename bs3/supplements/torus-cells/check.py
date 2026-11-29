"""Validate the manuscript maximal torus and quaternionic cell quotients on the stock BS³ core."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
from zipfile import ZipFile

import verifier

HERE = Path(__file__).resolve().parent
ARCHIVE = "6def2eff8930c07402dceca2fd824a9c3b7d30d7aff454a7f7b45f53c5a63448"
ENGINE = "5b57808ee3d36260a85b158d6e631fa1007ab98a3d00ff93e7b346289c9d3803"
CLIENT = "clients/TorusAndCells.v"
DECLARATIONS = {"torus_map", "torus_fiber_equivalence", "marked_torus_fiber", "cell_quotient",
                "classifier_base_fiber", "classifier_connectivity", "projective_truncation"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("job", "core-zip", "result", "rocq"):
        parser.add_argument("--" + flag, type=Path, required=True)
    args = parser.parse_args()
    args.wait_state = None
    if verifier.sha(Path(verifier.__file__)) != ENGINE or verifier.sha(HERE/"sources.zip") != ARCHIVE:
        raise ValueError("Unexpected verification driver or supplementary source package")
    if verifier.sha(args.core_zip) != verifier.CORE:
        raise ValueError("Unexpected core source archive")
    scanner = args.job/"package/source_scanner.py"
    with ZipFile(args.core_zip) as core:
        if hashlib.sha256(core.read("source_scanner.py")).hexdigest() != verifier.sha(scanner):
            raise ValueError("Core source scanner does not match the pinned archive")
    with ZipFile(HERE/"sources.zip") as source:
        manifest = json.loads(source.read("manifest.json"))
        if set(source.namelist()) != set(manifest["sources"]) | {"manifest.json"}:
            raise ValueError("Unexpected source archive member")
        src = {name:source.read(name) for name in manifest["sources"]}
        if src[CLIENT] != (HERE/CLIENT).read_bytes():
            raise ValueError("External client differs from frozen source")
    hits = runpy.run_path(str(scanner))["risk_scan"](src)
    if hits:
        raise ValueError(f"Supplementary source inspection requires review: {hits}")

    # Reuse the identical source/closure validator used for the existing downstream supplements.
    verifier.SUPPLEMENT = ARCHIVE
    def state(phase, **data):
        if args.result.is_dir():
            verifier.save(args.result/"progress.json", dict(phase=phase, **data))

    verifier.run(args, state)

    receipt = verifier.load(args.result/"receipt.json")
    union = verifier.load(args.result/"union-manifest.json")
    assumptions = verifier.load(args.result/"endpoint-assumptions.json")
    required = {"core/local/QuaternionicMaximalTorus.v", "core/local/FiniteOrbitDelooping.v",
                "core/local/SyntheticS3Delooping.v", "core/local/QuaternionicProjectiveSpace.v",
                "core/hott/Homotopy/EMSpace.v", "core/hott/Homotopy/PinSn.v"}
    if (set(assumptions) != {CLIENT} or set(assumptions[CLIENT]) != DECLARATIONS or
            receipt["roots"] != manifest["roots"] or receipt["compiled"] != len(src) or
            {n[11:] for n in union if n.startswith("supplement/")} != set(src) or
            not required <= union.keys() or receipt["checked"] != len(union)):
        raise ValueError("Incomplete scope, incoming core, or type and assumption reports")
    verifier.save(args.result/"source-review.json", dict(source_sha256=manifest["sources"],
                  manuscript_sha256=manifest["manuscript_sha256"], manuscript_paths=manifest["manuscript_paths"],
                  scanner_sha256=verifier.sha(scanner), findings=hits))
    receipt.update(passed=True, scope="original maximal torus and projective cell quotients on the validated BS3 core",
                   wrapper_sha256=verifier.sha(Path(__file__)),
                   source_review_sha256=verifier.sha(args.result/"source-review.json"),
                   steps_sha256=verifier.sha(args.result/"steps.json"))
    verifier.save(args.result/"receipt.json", receipt)
    state("passed", checked=receipt["checked"], seconds=receipt["seconds"])


if __name__ == "__main__":
    main()
