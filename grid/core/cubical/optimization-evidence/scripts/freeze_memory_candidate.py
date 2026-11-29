"""Reconstruct the six-level normalization and its measured memory schedule from source archives."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from apply_memory_schedule import fit


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("destination", type=Path)
    args = cli.parse_args()
    here = Path(__file__).resolve().parent
    base = here / "sources/cubical-structural-fe25245c.tar.gz"
    if digest(base) != "9ba6320b005682b7e8a9c6165b5e25ab5bc4f7948036d7a045051576ffa8bfb6":
        raise ValueError("Unexpected input release")
    root = args.destination.resolve()
    root.mkdir(exist_ok=False)
    with tarfile.open(base) as archive:
        for member in archive:
            rel = Path(member.name)
            if rel.parts[0] != "agda" or ".." in rel.parts or not member.isfile():
                raise ValueError(member.name)
            target = root.joinpath(*rel.parts[1:])
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as output, archive.extractfile(member) as source:
                shutil.copyfileobj(source, output)
    module = "Hopf.Carriers.Refinement.Local.CarrierRefinementEvaluation6"
    path = Path("src", *module.split(".")).with_suffix(".agda")
    checked = here / "comparison/verified/universal-six-a9eee25839"
    source = checked / "tree" / path
    receipt = json.loads((checked / "results/receipt.json").read_text())
    if digest(source) != receipt["source_sha256"] or receipt["exit_code"] != 0:
        raise ValueError("Unverified sixth comparison")
    shutil.copyfile(source, root / path)
    fit(root, here / "development/six-memory-profile.json", [module])
    dest = here / "sources" / ("cubical-memory-" + digest(root / "manifest.json")[:12] + ".tar.gz")
    subprocess.run([sys.executable, str(here/"candidate_source.py"), str(root), str(dest)], check=True)
    print(root, flush=True)


if __name__ == "__main__":
    main()
