"""Record source changes and compare every original declaration signature in changed modules."""
from collections import Counter
import argparse
import difflib
import hashlib
import json
from pathlib import Path
import re
import zipfile

from stage import ZIP_SHA


def signatures(text):
    lines=text.splitlines()
    declarations={}
    for i,line in enumerate(lines):
        found=re.fullmatch(r"( *)([^ (){}:]+)\s+:(?:\s.*)?",line)
        if not found:
            continue
        indentation,name=found.groups()
        rest=[]
        for row in lines[i+1:]:
            if not row.strip() or len(row)-len(row.lstrip(" "))<=len(indentation):
                break
            rest.append(row)
        declarations.setdefault(name,[]).append("\n".join([line]+rest))
    return declarations


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("baseline","candidate","out"):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    with args.baseline.open("rb") as stream:
        assert hashlib.file_digest(stream,"sha256").hexdigest()==ZIP_SHA
    args.out.mkdir(exist_ok=True,parents=True)
    base="uniform-hopf/agda/"
    candidate=json.loads((args.candidate/"manifest.json").read_text())
    with zipfile.ZipFile(args.baseline) as zipf:
        original=json.loads(zipf.read(base+"manifest.json"))
        old={k:v for k,v in original["files"].items() if k.endswith(".agda")}
        new={k:v for k,v in candidate["files"].items() if k.endswith(".agda")}
        assert set(old)==set(new) and len(old)==782
        audit={}
        diffs=[]
        for name in sorted(old):
            if old[name]==new[name]:
                continue
            original_text=zipf.read(base+name).decode()
            new_text=(args.candidate/name).read_text()
            old_sigs=signatures(original_text);new_sigs=signatures(new_text)
            for ident,rows in old_sigs.items():
                assert not (Counter(rows)-Counter(new_sigs.get(ident,[]))),(name,ident)
            audit[name]={"previous_sha256":old[name],"candidate_sha256":new[name],
                         "preserved_original_signature_blocks":sum(len(v) for v in old_sigs.values()),
                         "added_named_declarations":sorted(set(new_sigs)-set(old_sigs))}
            diffs+=difflib.unified_diff(original_text.splitlines(keepends=True),new_text.splitlines(keepends=True),
                                        fromfile="baseline/"+name,tofile="candidate/"+name)
        graph="evidence/compiler-graph.dot"
        assert zipf.read(base+graph)==(args.candidate/graph).read_bytes()
        inventory=json.loads((args.candidate/"evidence/inventory.json").read_text())
        assert candidate["build"]["clients"]==original["build"]["clients"]
        assert candidate["build"]["endpoints"]==original["build"]["endpoints"]
        assert candidate["builtin_files"]==original["builtin_files"]
        assert not any((v.startswith("client/") or v.startswith("dependencies/")) for v in audit)
        expected={"changed_proof_sources":audit,"unchanged_proof_sources":len(new)-len(audit),
                  "source_count":len(new),"graph_sha256":candidate["files"][graph],
                  "unchanged_external_clients":candidate["build"]["clients"],
                  "unchanged_endpoints":candidate["build"]["endpoints"],
                  "module_layers":dict(Counter(x["layer"] for x in inventory["modules"].values())),
                  "method":"Supplementary source-text signature comparison in the changed modules, with full type checking supplied by the compiler receipt."}
        (args.out/"changed-proofs.diff").write_text("".join(diffs))
        (args.out/"proof-sources.json").write_text(json.dumps(expected,indent=2)+"\n")
        print(json.dumps({"changed":len(audit),"unchanged":len(new)-len(audit),"signatures":sum(m["preserved_original_signature_blocks"] for m in audit.values())}))


if __name__=="__main__":
    main()
