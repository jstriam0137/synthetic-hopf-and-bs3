"""Replay the released BS³ Rocq build in a fresh Linux/WSL job directory."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
SOURCE_SHA256 = "1da1dc45ced03fe385a9d8379fe19a519bffbe56ddb29197d726763fae814a53"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("job", type=Path, help="a new job directory on a native Linux filesystem")
    parser.add_argument("--prepare-only", action="store_true", help="materialize and verify the inputs")
    args = parser.parse_args()
    archive = HERE / "bs3-rocq-source.zip"
    if hashlib.sha256(archive.read_bytes()).hexdigest() != SOURCE_SHA256:
        raise ValueError("The frozen build input differs from the verified release")
    manifest = json.loads((HERE / "source-hashes.json").read_bytes())
    for name, expected in manifest.items():
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"The browsable source differs from the release: {name}")
    job = args.job.resolve()
    job.mkdir(parents=True, exist_ok=False)
    package = job / "build-input/rocq/package"
    with ZipFile(archive) as source:
        source.extractall(package)
    if args.prepare_only:
        print(f"Prepared {len(manifest)} matched source files and frozen inputs in {package}")
        return
    subprocess.run(["bash", str(package / "build.sh"), str(job / "replay")], cwd=package, check=True)


if __name__ == "__main__":
    main()
