"""Write and re-open a deterministic source-only archive of the candidate before benchmarking."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import tarfile


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source",type=Path)
    cli.add_argument("destination",type=Path)
    args=cli.parse_args()
    p=args.source; out=args.destination
    assert not any(p.rglob("*.agdai"))
    m=json.loads((p/"manifest.json").read_text())
    files={**m["files"],"manifest.json":digest(p/"manifest.json")}
    assert len([n for n in files if n.endswith(".agda")])==782
    out.parent.mkdir(parents=True,exist_ok=True)
    with out.open("xb") as raw,gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0) as gz,tarfile.open(fileobj=gz,mode="w") as tar:
        for rel,d in sorted(files.items()):
            path=p/rel; assert digest(path)==d
            info=tarfile.TarInfo("agda/"+rel)
            info.size=path.stat().st_size;info.mode=0o644
            with path.open("rb") as f:
                tar.addfile(info,f)
    with tarfile.open(out) as tar:
        names={n.removeprefix("agda/") for n in tar.getnames()}
        assert names==set(files)
        for member in tar:
            assert hashlib.file_digest(tar.extractfile(member),"sha256").hexdigest()==files[member.name.removeprefix("agda/")]
    result={"archive":out.name,"archive_sha256":digest(out),"bytes":out.stat().st_size,
            "manifest_sha256":files["manifest.json"],"proof_sources":782,"interfaces":0,"member_count":len(files)}
    out.with_name(out.name+".json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))


if __name__=="__main__":
    main()
