# Terminology and migration glossary

Both naming passes passed fresh checks; the frozen releases remain preserved originals.
`module-map.json` records every moved module; `identifier-map.json` records every
changed Rocq identifier. No mathematical proof is replaced by this migration.

| Previous term or label | Library terminology | Meaning |
|---|---|---|
| C150, C151, C151Z, C152 and variant prefixes | Hopf subdirectories by subject | Development checkpoint names have no mathematical meaning. |
| Ordinary, strictfree | omitted from module names | The whole Rocq package uses ordinary HoTT; this is documented once. |
| 151 / 152 at the end of an identifier | omitted | Historical checkpoint, not a dimension. |
| Carrier program | carrier restriction data | Combinatorial restrictions and their laws. |
| Carrier environment | coherent extension data | Dependent data used to extend and evaluate sections. |
| Reader / reading / readback | evaluation / evaluation law | Evaluation of a target section along a carrier. |
| Room | extension space | Space of compatible local extensions. |
| Shadow lift | source comparison | Comparison with the source cochain. |
| Joint comparison | compatible comparison | Value equality together with transported boundary equality. |
| Collage | carrier correspondence | Retained as Collage in modules: the combined source/target incidence construction. |
| Native | canonical | Evaluation built from the specified carrier, including boundary histories. |
| Factory / four cases | sphere instances / Hopf spheres | Common construction specialized to the four normed algebra tags. |
| Fast / lean / optimized | structural | Proof organization, not a different theorem. |
| Solid | constant-section equivalence | Not the assertion that the coefficient type or every section space is contractible. |
| Normalized map | map preserving specified constant sections | Includes the preservation path; it is not only the underlying function. |
| 2, 4, 8, 9, 15, 17 in stage names | retained mathematical heights | Rank bounds and finite cochain stages; deleting these would lose meaning. |

The migration renames modules, checkpoint-suffixed Rocq declarations,
352 further Rocq identifiers and five Agda identifiers. The detailed
maps are in `ROCQ_NAMING_PASS.md` and `AGDA_NAMING_PASS.md`. Short mathematical binders such as x, y, X, U and V remain.
Deep helper names are kept where a scope-aware rename or a better mathematical
description requires further review. Full upstream style compliance is not yet
claimed. No record eta rule, opacity, universe parameter or implicit-argument
policy is changed merely for formatting.
