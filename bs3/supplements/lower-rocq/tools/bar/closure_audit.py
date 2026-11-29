"""Audit the combined rank-one supplement's fresh, source-hashed kernel closure."""
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"singular"))
from source_audit import axiom, forbidden, uncomment


PUBLIC = {
    "ClassifyingSpace.ClassifyingSpace.bloop",
    "ClassifyingSpace.ClassifyingSpace.bloop_pp",
    "ClassifyingSpace.ClassifyingSpace.ClassifyingSpace_ind_beta_bloop",
    "ClassifyingSpace.ClassifyingSpace.istrunc_ClassifyingSpace",
    "Core.Trunc.istrunc_truncation",
    "GraphQuotient.GraphQuotient.gqglue",
    "GraphQuotient.GraphQuotient.GraphQuotient_ind_beta_gqglue",
    "Overture.Funext", "Overture.isequiv_apD10",
    "Universe.isequiv_equiv_path", "Universe.Univalence", "Universe.Univalence_implies_Funext",
}
SHORT_NAMES = {
    "Funext": "Overture.Funext",
    "Univalence": "Universe.Univalence",
    "Univalence_implies_Funext": "Universe.Univalence_implies_Funext",
    "isequiv_apD10": "Overture.isequiv_apD10",
    "istrunc_truncation": "Core.Trunc.istrunc_truncation",
    "isequiv_equiv_path": "Universe.isequiv_equiv_path",
}
INSTANCES = {
    "hott/Types/Universe.v": ["Univalence_implies_Funext"],
    "hott/Truncations/Core.v": ["istrunc_truncation"],
    "hott/Homotopy/ClassifyingSpace.v": ["istrunc_ClassifyingSpace", "ClassifyingSpace_ind_beta_bloop"],
}


def audit(work, logdir, manifest):
    declarations = {}
    for name in manifest:
        source = uncomment((work/name).read_text())
        primitive_names = [m.group(1) for m in axiom.finditer(source)]
        if primitive_names:
            declarations[name] = primitive_names
            if not name.startswith("hott/"):
                raise ValueError((name, primitive_names))
        hits = list(forbidden.finditer(source))
        expected = INSTANCES.get(name, [])
        if len(hits) != len(expected):
            raise ValueError((name, [m.group() for m in hits]))
        for hit, primitive in zip(hits, expected):
            cut = source[:hit.start()].split("Admitted.")[-1]
            if hit.group() != "Admitted" or primitive not in cut[-950:]:
                raise ValueError((name, primitive, hit.group()))
    public = sorted({SHORT_NAMES.get(m, m) for path in logdir.glob("*.v.log")
                     for m in re.findall(r"^([A-Za-z][A-Za-z0-9_.]+) :", path.read_text(), re.M)})
    if not public or set(public)-PUBLIC:
        raise ValueError(("Unexpected public assumptions", set(public)-PUBLIC))
    kernel = (logdir/"kernel.log").read_text()
    for marker in ("Set is predicative", "Constants/Inductives relying on type-in-type: <none>",
                   "Constants/Inductives relying on unsafe (co)fixpoints: <none>",
                   "Inductives whose positivity is assumed: <none>"):
        if marker not in kernel:
            raise ValueError(marker)
    result = dict(manifest_count=len(manifest), public_assumptions=public, printed_short_names=SHORT_NAMES,
                  upstream_primitive_terminators=INSTANCES, axiom_or_parameter_sources=declarations,
                  kernel_context=kernel.split("CONTEXT SUMMARY")[-1])
    (logdir/"foundations.json").write_text(json.dumps(result, indent=2))
