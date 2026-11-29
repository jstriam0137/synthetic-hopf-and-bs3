"""Replay the stock BS³ core and its checked torus and cell-quotient supplement."""
import argparse
import hashlib
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
CORE = "1da1dc45ced03fe385a9d8379fe19a519bffbe56ddb29197d726763fae814a53"
SUPPLEMENT = "6def2eff8930c07402dceca2fd824a9c3b7d30d7aff454a7f7b45f53c5a63448"


def prepare(directory, core):
    data = core.read_bytes()
    with ZipFile(io.BytesIO(data)) as z:
        if "bs3-rocq-source.zip" in z.namelist():
            data = z.read("bs3-rocq-source.zip")
    if hashlib.sha256(data).hexdigest() != CORE:
        raise ValueError("Core source differs from the accepted BS³ release")
    if hashlib.sha256((HERE / "sources.zip").read_bytes()).hexdigest() != SUPPLEMENT:
        raise ValueError("Supplementary source package differs from the accepted replay")
    archive = directory / "core-source.zip"
    archive.write_bytes(data)
    package = directory / "package"
    with ZipFile(archive) as frozen:
        frozen.extractall(package)
    return archive, package


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("job", type=Path, help="new native Linux work directory for the full replay")
    parser.add_argument("--core-archive", type=Path,
                        help="stock BS³ release ZIP or its inner bs3-rocq-source.zip")
    parser.add_argument("--switch", help="pinned opam switch (default: active switch)")
    parser.add_argument("--preflight", action="store_true", help="check the frozen inputs and compiler only")
    args = parser.parse_args()
    core = args.core_archive
    if core is None:
        core = HERE / "../../rocq/bs3-rocq-source.zip"
    switch = args.switch or os.environ.get("OPAMSWITCH") or subprocess.check_output(
        ["opam", "switch", "show"], text=True).strip()
    env = dict(os.environ, OPAMSWITCH=switch)
    bindir = subprocess.check_output(["opam", "var", "bin", "--switch=" + switch], text=True).strip()
    rocq = Path(bindir) / "rocq"
    if args.preflight:
        with tempfile.TemporaryDirectory(prefix="hopf-torus-inputs-") as tmp:
            _, pkg = prepare(Path(tmp), core)
            subprocess.run([sys.executable, "-B", str(pkg / "verify_inputs.py"), "--compiler",
                            str(rocq), str(pkg)], check=True, env=env)
        print("Source and compiler preflight passed.")
        return
    job = args.job.resolve()
    job.mkdir(parents=True, exist_ok=False)
    archive, pkg = prepare(job, core)
    subprocess.run(["bash", str(pkg / "build.sh"), str(job / "replay")], cwd=pkg, env=env, check=True)
    subprocess.run([sys.executable, "-Bu", str(HERE / "check.py"), "--job", str(job),
                    "--core-zip", str(archive), "--rocq", str(rocq), "--result", str(job / "supplement")],
                   check=True, env=env)


if __name__ == "__main__":
    main()
