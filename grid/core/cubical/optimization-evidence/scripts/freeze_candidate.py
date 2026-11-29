"""Apply a measured-cost schedule and a GHC nursery to a source-only baseline or proof variant."""
import argparse
import hashlib
import json
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("package",type=Path)
    cli.add_argument("plan",type=Path)
    cli.add_argument("--proof-change",action="append",default=[])
    args=cli.parse_args()
    root=args.package
    manifest=json.loads((root/"manifest.json").read_text())
    imported=json.loads((root/"evidence/inventory.json").read_text())
    scheduling=json.loads(args.plan.read_text())
    profile=manifest["build"]["parallel"]
    profile["anchors"]+=scheduling["added_anchors"]
    profile["estimated_module_seconds"]=scheduling["module_seconds"]
    if profile["workers"]!=3:
        raise ValueError("Original three-worker cap differs")
    runner=root/"build.py"
    src=runner.read_text()
    old='["\x2bRTS", "-M8192M", "-N1", "-s", "-RTS"]'
    if src.count(old)!=1:
        raise ValueError("Unexpected runtime controls")
    runner.write_text(src.replace(old,'["+RTS", "-M8192M", "-N1", "-A32M", "-s", "-RTS"]'))
    if args.proof_change:
        for name in args.proof_change:
            item=imported["modules"][name]
            if item["layer"]!="project":
                raise ValueError("Expected project source")
            manifest["files"][item["source"]]=item["sha256"]=sha(root/item["source"])
        (root/"evidence/inventory.json").write_text(json.dumps(imported,ensure_ascii=False,indent=2)+"\n")
        manifest["files"]["evidence/inventory.json"]=sha(root/"evidence/inventory.json")
    manifest["files"]["build.py"]=sha(runner)
    (root/"manifest.json").write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+"\n")
    print(sha(root/"manifest.json"))


if __name__=="__main__":
    main()
