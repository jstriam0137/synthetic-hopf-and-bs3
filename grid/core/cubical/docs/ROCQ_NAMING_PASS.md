**Applied and accepted after fresh source validation.**

# Rocq declaration naming pass

The table records the applied naming migration.
No opacity, universe binder, matching data or proof is changed. Names colliding
with any existing identifier in the selected project or HoTT sources are kept
for manual review; the machine-readable map lists those cases.

| Current term | Proposed term | Meaning |
|---|---|---|
| OrdinaryRegion | DecidableRegion | Decidable proposition-valued region closed under the incidence relation |
| OrdinaryCover | BinaryRegionCover | Two subregions with specified overlap and covering choices |
| OrdinaryFacetPair | DisjointRegionPair | Two disjoint regions; the generic record does not assume they are geometric facets |
| OrdinaryStage | SuspensionStage | Descent data identifying sections with maps out of a suspension |
| OrdinaryCoefficientRoom | CoefficientChartData | Inclusion and equivalence of its restricted coefficient map |
| OrdinaryWallModel | WallSectionChart | Wall-to-section equivalence with its specified constant-section law |
| ordinary_room | region_sections17 | Coherent sections at the actual bounded height 17 |
| ordinary_clip | intersect_regions | Intersection of two regions |
| ordinary_include | predicate_inclusion | Pointwise implication between membership predicates |
| finite_*_translation_equiv | isequiv_finite_*_translation | IsEquiv proof, named by the property it establishes |
| four_fiber_north/south | equiv_hopf_fiber_north/south | Equivalence for each pole homotopy fibre |

The remaining noncolliding `ordinary_` prefixes are removed mechanically. Their
descriptive mathematical suffixes and rank indices remain. Short mathematical
binders remain unchanged. `rocq-naming-pass.json` records every exact replacement.
