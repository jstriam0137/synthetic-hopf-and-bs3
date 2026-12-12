"""Inventory compiler options and the transitive proof-source trust boundary."""
import hashlib
import re

BAD_OPTIONS = {
    "--two-level","--with-K","--allow-unsolved-metas","--no-universe-check",
    "--type-in-type","--omega-in-omega","--no-positivity-check","--no-termination-check",
    "--allow-incomplete-matches","--allow-exec","--injective-type-constructors","--rewriting"
}
DANGEROUS = re.compile(r'\{\-#\s*(?:TERMINATING|NON_TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK)\b')
def code_only(source):
    out=[]; comment=0; i=0
    while i<len(source):
        if comment:
            if source.startswith("{-",i):comment+=1;i+=2
            elif source.startswith("-}",i):comment-=1;i+=2
            elif source[i]=="\n":out.append("\n");i+=1
            else:i+=1
        elif source.startswith("{-#",i):
            end=source.find("#-}",i+3)
            if end<0:raise ValueError("unterminated pragma")
            out.append(source[i:end+3]);i=end+3
        elif source.startswith("{-",i):comment=1;i+=2;out.append(" ")
        elif source.startswith("--",i):
            end=source.find("\n",i+2)
            i=len(source) if end<0 else end
        elif source[i]=='"':
            j=i+1
            while j<len(source):
                if source[j]=="\\":j+=2
                elif source[j]=='"':j+=1;break
                else:j+=1
            out.append('""');i=j
        else:out.append(source[i]);i+=1
    return "".join(out)

def audit(paths, work, prim):
    report={"kernel":"Agda safe one-level Cubical, pinned compiler and runtime",
            "project_and_dependency_options":{},"compiler_primitives":{},
            "pinned_cubical_primitive_interfaces":{},"violations":[]}
    flags={}
    for n,p in sorted(paths.items()):
        raw=code_only(p.read_text())
        ps=re.findall(r"\{\-#\s*OPTIONS\b(.*?)#-\}",raw,re.S)
        opts=sorted(set(re.findall(r"--[A-Za-z0-9_.=\-]+"," ".join(ps))))
        if prim in p.parents:
            report["compiler_primitives"][n]={"options":opts,"builtin_bindings":sorted(set(
               re.findall(r'\{\-#\s*BUILTIN\s+(\S+)',raw)))}
            continue
        assert work in p.parents
        for option in opts:flags.setdefault(option,[]).append(n)
        invalid=sorted(set(v.split("=")[0] for v in opts)&BAD_OPTIONS)
        if invalid:report["violations"].append([n,"compiler option",invalid])
        if DANGEROUS.search(raw):report["violations"].append([n,"unsafe termination/positivity/universe pragma"])
        if re.search(r'(?<![\w.])SSet(?:ω|\b)|Agda\.Builtin\.Strict',raw):
            # This checked upstream façade publicly imports SSet from Agda.Primitive
            # and gives the builtin Sub its ordinary signature over a partial element.
            # Recognize only the reviewed bytes at the pinned dependency path.
            digest=hashlib.sha256(p.read_bytes()).hexdigest()
            if (p == work/"cubical/Cubical/Core/Primitives.agda"
                    and n=="Cubical.Core.Primitives"
                    and digest=="504e5d844cc67c23f0ea6702ac94ec124e24c7721b2f00a4d8fef7e6dd16ec6d"):
                report["pinned_cubical_primitive_interfaces"][n]={
                    "sha256":digest,
                    "scope":"Agda.Primitive SSet re-export and codomain of the builtin cubical Sub alias A [ φ ↦ u ]"}
            else:
                report["violations"].append([n,"strict universe dependency"])
        if re.search(r'(?m)^\s*postulate(?:\s|$)',raw):
            report["violations"].append([n,"nonbuiltin postulate declaration"])
    report["project_and_dependency_options"]=flags
    return report

