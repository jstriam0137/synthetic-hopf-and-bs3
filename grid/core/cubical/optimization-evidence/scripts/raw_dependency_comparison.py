"""Compare the actual dependency closure of the raw multiplication to the validated release."""
from pathlib import Path
import argparse
import hashlib
import json
import sys
import tarfile
import zipfile

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("baseline",type=Path)
    cli.add_argument("candidate",type=Path)
    cli.add_argument("output",type=Path)
    a=cli.parse_args()
    sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"uniform-hopf-library/agda"))
    from agda_parallel import graph_edges
    with zipfile.ZipFile(a.baseline) as z,tarfile.open(a.candidate) as t:
        old=lambda n:z.read("uniform-hopf/agda/"+n)
        content={m.name.removeprefix("agda/"):t.extractfile(m).read() for m in t if m.isfile()}
        new=content.__getitem__
        inv=json.loads(new("evidence/inventory.json"))["modules"]
        oldinv=json.loads(old("evidence/inventory.json"))["modules"]
        if json.loads(old("manifest.json"))["builtin_files"]!=json.loads(new("manifest.json"))["builtin_files"]:
            raise ValueError("Builtin pins differ")
        graph=graph_edges(new("evidence/compiler-graph.dot").decode())
        if old("evidence/compiler-graph.dot")!=new("evidence/compiler-graph.dot"):raise ValueError("Graph differs")
        closure=set()
        roots=["Hopf.Cochains.UniformGridMultiplication","Hopf.Cochains.MixedFinitePairObservations","Hopf.Spheres.Index"]
        stack=roots.copy()
        while stack:
            n=stack.pop()
            if n not in closure:
                closure.add(n)
                stack.extend(graph.get(n,()))
        files={}
        changed=[]
        for n in sorted(closure):
            if n not in inv:
                if not n.startswith("Agda."):raise ValueError(n)
                continue
            p=inv[n]["source"]
            if p not in content and n.startswith("Agda."):
                if oldinv[n]!=inv[n]:raise ValueError(n)
                files[n]=inv[n]["sha256"]
                continue
            before=old(p);after=new(p)
            files[n]=hashlib.sha256(after).hexdigest()
            if before!=after:
                if n!="Hopf.Foundations.NormalizedSourceComposition" or not after.startswith(before):
                    raise ValueError("Change to existing raw/unit declaration "+n)
                tail=after[len(before):]
                if not tail.lstrip().startswith(b"-- Restrict a fully specified comparison") or not tail.rstrip().endswith(b"cong (cong f) e"):
                    raise ValueError("Unexpected helper")
                changed.append({"module":n,"prefix_sha256":hashlib.sha256(before).hexdigest(),
                                "addition_sha256":hashlib.sha256(tail).hexdigest(),"appended_bytes":len(tail)})
        checks={}
        for p in ("src/Hopf/Spheres/Index.agda","src/Hopf/Spheres/Assembly.agda","src/Hopf/Spheres/HopfSpheresFromEvaluation.agda","src/Hopf/Homotopy/NormalizedHopf.agda"):
            checks[p]={"same":old(p)==new(p),"sha256":hashlib.sha256(new(p)).hexdigest()}
        result=dict(roots=roots,raw_and_unit_closure=files,append_only=changed,
                    declarations_selecting_point_and_assembly=checks)
        a.output.write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
        print(len(files),changed,checks)

if __name__=="__main__":main()
