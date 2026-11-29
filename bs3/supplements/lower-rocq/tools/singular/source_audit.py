"""Review source constructs in the precise kernel-checked supplement closure."""
import hashlib
import json
from pathlib import Path
import re
import sys
import zipfile

HERE = Path(__file__).resolve().parent
comment = re.compile(r"\(\*|\*\)")
token = re.compile(r"\(\*|\"(?:\"\"|[^\"])*\"")
axiom = re.compile(r"\b(?:Axiom(?:s)?|Parameter(?:s)?)\s+(\S+)")
forbidden = re.compile(r"\b(?:Admitted|admit|SProp|eq_rect_eq|vm_cast_no_check|native_cast_no_check)\b|"
                       r"\b(?:Unset\s+(?:Guard|Positivity|Universe|Elimination)\s+Checking|Set\s+(?:Type\s+in\s+Type|Allow\s+StrictProp))\b")
primitive_instances = {
    "hott/Truncations/Core.v": "istrunc_truncation",
    "hott/Types/Universe.v": "Univalence_implies_Funext",
}

def uncomment(source):
    depth = 0
    last = 0
    out = []
    while match := (comment if depth else token).search(source,last):
        if not depth:
            out.append(source[last:match.start()])
        if match.group() == "(*":
            depth += 1
        elif match.group() == "*)":
            depth -= 1
        assert depth >= 0, (match.start(),source[max(0,match.start()-80):match.end()+45])
        last = match.end()
    assert depth == 0
    out.append(source[last:])
    return "".join(out)

def main():
    receipt = Path(sys.argv[1]).resolve()
    data = json.loads(receipt.read_text())
    directory = receipt.parent
    manifest = json.loads((directory / "manifest.json").read_text())
    assert data["status"] in ("passed", "checking source audit")
    pins = json.loads((HERE / "dependency-pins.json").read_text())
    assert pins == {n:h for n,h in manifest.items() if n.startswith("hott/")}
    axiom_sources = {}
    findings = {}
    with zipfile.ZipFile(HERE / "Coq-HoTT-sources.zip") as z:
        for name, digest in manifest.items():
            source = z.read(name) if name.startswith("hott/") else (HERE / Path(name).name).read_bytes()
            assert hashlib.sha256(source).hexdigest() == digest, name
            try:
                clean = uncomment(source.decode())
            except AssertionError as problem:
                raise ValueError((name,str(problem))) from problem
            axioms = axiom.findall(clean)
            if axioms:
                axiom_sources[name] = axioms
            if name in primitive_instances:
                primitive = primitive_instances[name]
                # Verify the terminator belongs to this single named instance
                # with precisely the pinned contents of the upstream source.
                pattern = r"\bInstance\s+" + primitive + r"\b[^.]*?\.\s*Admitted\."
                clean, count = re.subn(pattern, "", clean)
                assert count == 1, name
            if hits := sorted(set(forbidden.findall(clean))):
                findings[name] = hits
    assert not any(n.startswith("src/") for n in axiom_sources), axiom_sources
    assert not findings, findings
    for event in data["events"]:
        assert event["exit"] == 0
        assert hashlib.sha256((directory / event["log"]).read_bytes()).hexdigest() == event["log_sha256"]
    out = {"bound_sources": len(manifest), "upstream": len(pins),
           "project": len(manifest)-len(pins),
           "axiom_and_parameter_declarations_in_imported_files": axiom_sources,
           "upstream_primitive_instances_with_admitted_terminators": primitive_instances,
           "flag_scan": findings}
    (directory / "source-audit.json").write_text(json.dumps(out, indent=2) + "\n")
    print(f"{len(manifest)} current sources and {len(data['events'])} complete command logs match the clean receipt.")

if __name__ == "__main__":
    main()
