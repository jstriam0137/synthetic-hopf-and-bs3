"""Stage a private Cubical development copy of the hash-pinned, independently rebuilt ZIP."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import zipfile

ZIP_SHA = '0ad45851ac85c86ae555b12d9d6a13f047715966c3d4b13502fa400dbc1e3f6e'


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("zip", type=Path)
    cli.add_argument("root", type=Path)
    cli.add_argument("--warm", type=Path, help="private development only, source-matched original Agda build")
    args = cli.parse_args()
    if digest(args.zip) != ZIP_SHA:
        raise ValueError("Baseline archive hash differs")
    out = args.root.resolve()
    out.mkdir(parents=True, exist_ok=False)
    with zipfile.ZipFile(args.zip) as z:
        prefix = "uniform-hopf/"
        hashes = json.loads(z.read(prefix + "PACKAGE_SHA256.json"))
        for member, fingerprint in hashes.items():
            if not member.startswith("agda/"):
                continue
            relative = Path(member).relative_to("agda")
            target = (out / relative).resolve()
            if not target.is_relative_to(out):
                raise ValueError(member)
            data = z.read(prefix + member)
            if hashlib.sha256(data).hexdigest() != fingerprint:
                raise ValueError(member)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    manifest = json.loads((out / "manifest.json").read_text())
    proofs = {k:v for k,v in manifest['files'].items() if k.endswith(".agda")}
    if len(proofs) != 782 or any(digest(out / k) != v for k,v in proofs.items()):
        raise ValueError("Baseline proof sources differ")
    if args.warm:
        prior = json.loads((args.warm / "receipt.json").read_text())
        if prior['source_manifest_sha256'] != digest(out / "manifest.json") or prior['exit_code']:
            raise ValueError("Wrong warm proof source closure")
        for k,v in proofs.items():
            if digest(args.warm / k) != v:
                raise ValueError("Different warm source at " + k)
        for folder in ("src", "dependencies", "client"):
            for interface in (args.warm/folder).rglob("*.agdai"):
                target=out/interface.relative_to(args.warm)
                target.parent.mkdir(exist_ok=True,parents=True)
                shutil.copy2(interface,target)
        # The audited driver builds src/ outside a project .agda-lib, leaving
        # interfaces beside project sources. Replicate that layout in warm tests.
        project=out/"synthetic-hopf.agda-lib"
        project.rename(out/"synthetic-hopf.agda-lib.packaged")
        (out / "libraries").write_text(str(out / "dependencies/cubical/cubical.agda-lib")+"\n")
    print(json.dumps(dict(directory=str(out),warm=bool(args.warm),source_count=len(proofs),zip=ZIP_SHA)))


if __name__ == "__main__":
    main()
