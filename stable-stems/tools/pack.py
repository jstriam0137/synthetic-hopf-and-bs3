"""Materialize the pinned Agda source ZIP from the shared repository."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import tempfile
import zipfile

STEMS = Path(__file__).resolve().parents[1]
ROOT = STEMS.parent


def pack(output):
    layout = json.loads((STEMS / "release.json").read_bytes())
    # Assemble in a temporary file. Publish only after all inputs and the ZIP match.
    output = output.resolve()
    output.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        target = Path(tmp) / "assembled.zip"
        with zipfile.ZipFile(target, "x") as z:
            for dest, (local, expected) in sorted(layout["files"].items()):
                p = (ROOT / local).resolve()
                if not p.is_relative_to(ROOT) or ".." in PurePosixPath(dest).parts or dest.startswith("/"):
                    raise ValueError(f"Untrusted path {local} -> {dest}")
                data = p.read_bytes()
                if hashlib.sha256(data).hexdigest() != expected:
                    raise ValueError(f"Source changed since this release: {local}")
                entry = zipfile.ZipInfo(dest, date_time=(2026, 12, 12, 0, 0, 0))
                entry.create_system = 3
                z.writestr(entry, data, compress_type=zipfile.ZIP_DEFLATED)
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        if digest != layout["archive_sha256"]:
            raise ValueError("ZIP digest mismatch despite matching inputs. Use the pinned Linux Python/zlib versions.")
        if output.exists():
            if output.read_bytes() != target.read_bytes():
                raise FileExistsError(f"Choose an unused output path: {output}")
        else:
            target.rename(output)
    print(digest, output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    pack(parser.parse_args().output)
