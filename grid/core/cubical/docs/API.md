# Public API and proof-route guide

Paths below are relative to this document. They refer to the renamed candidate;
its validation state is recorded in [STATUS](../STATUS.md). No additional proof
obligation is an argument to either combined four-case endpoint.

## Rocq

Import `SyntheticHopf.Spheres.Hopf`, with the vendored `HoTT` root configured.
The [public module](../../ordinary/rocq/project/Spheres/Hopf.v) is indexed by `HopfAlgebra`,
whose constructors are `RealAlgebra`, `ComplexAlgebra`, `QuaternionAlgebra` and
`OctonionAlgebra`. Their sphere dimensions are 0, 1, 3 and 7.

| Declaration | Content |
|---|---|
| `finite_multiplication a` | Raw operation built from the finite carrier |
| `isequiv_finite_left_translation a`, `isequiv_finite_right_translation a` | `IsEquiv` proofs for every raw translation |
| `sphere_hspace a` | Normalized `IsHSpace (psphere (algebra_dimension a))` |
| `sphere_multiplication a`, `sphere_unit a` | Chosen operation and point |
| `sphere_left_identity a`, `sphere_right_identity a` | Both specified unit homotopies |
| `sphere_unit_coherence a` | Agreement of the unit homotopies at the point |
| `sphere_hopf a` | Full spherical Hopf data, including the chosen H-space |
| `sphere_hopf_product a` | Identifies that H-space with `sphere_hspace a` |
| `hopf_family a` | Family over the next-dimensional standard sphere |
| `equiv_hopf_total_sphere a` | Equivalence from its dependent sum to the total sphere |
| `hopf_projection a`, `hopf_projection_total a` | Map on the standard total sphere and compatibility with first projection |
| `equiv_hopf_north a`, `equiv_hopf_south a` | Maps from the model sphere to the two family fibres |
| `hopf_meridian a` | Meridian transport acts by the chosen multiplication |
| `equiv_hopf_fiber a z` | Homotopy fibre of the projection equivalent to the family fibre |
| `merely_spherical_hopf_fibers a z` | Truncated equivalence of any homotopy fibre with the model sphere |

The specialized `real_*`, `complex_*`, `quaternionic_*` and `octonionic_*`
declarations expose the four familiar types. Their exact universe instances and
univalence context are checked in [HopfSpheresClient.v](../../ordinary/rocq/client/HopfSpheresClient.v).
Raw translation predicates use the upstream `isequiv_` naming convention.

## Cubical Agda

Import [Hopf.Spheres.HopfSpheres](../agda/src/Hopf/Spheres/HopfSpheres.agda).
The tags in [Hopf.Spheres.Index](../../../shared/src/Hopf/Spheres/Index.agda) are
`real`, `complex`, `quaternionic`, `octonionic`. The public module supplies `raw`,
`unit`, `divideLeft`, `divideRight` and `At a`.

| Declaration in `At a` | Content |
|---|---|
| `hspace`, `multiply` | Normalized H-space and its operation |
| `leftUnit`, `rightUnit`, `coherent` | Two unit paths and their agreement at the point |
| `normalizedLeft`, `normalizedRight` | Equivalence proofs for every normalized translation |
| `normalizedMultiplicationFormula` | Formula connecting normalized and raw multiplication |
| `family`, `totalEquiv` | Family over the base sphere and equivalence with the total sphere |
| `projection`, `projectionTotal` | Projection on the standard sphere and dependent-sum compatibility |
| `fiberChart`, `fibersMerely` | Actual comparison with the family fibre, then truncated sphere comparison |
| `northChart`, `southChart` | Family pole fibres equivalent to the model sphere |
| `enterNorth`, `enterSouth`, `meridianTransport` | Chosen clutching charts and transport equation |

Read [Assembly](../agda/src/Hopf/Spheres/Assembly.agda) for the shared interface
and [the combined client](../agda/client/Hopf/Tests/Spheres/HopfSpheresClient.agda)
for all specialized types. The lower-level `HopfSpheresFromEvaluation` module is
parameterized by coherent evaluation data; the public `HopfSpheres` module
supplies those data itself. It is the latter that closes the construction.

## Source guide for the mathematical argument

The [manuscript](MANUSCRIPT.md) explains the relationships and citations.
`module-map.json` is the exhaustive old-to-new module map; the table below is a
reading order, not a claim that the listed files alone form the dependency closure.

| Stage | Rocq | Cubical Agda |
|---|---|---|
| Signed multiplication and active coordinate blocks | `Algebra.FiniteAlgebra`, `Algebra.OctonionNorm` | `Hopf.Algebra`, finite-coordinate certificates |
| Grid geometry and target restrictions | `Geometry.Cells`, `Carriers.ArithmeticCarrier` | `Hopf.Geometry`, `Hopf.Carriers.FiniteGridCarrier` |
| Coherent sections, restrictions and constants | `Cochains.GradedSections` and successor stages | `Hopf.Cochains.BoundedCochains` and successor stages |
| Local extension and comparison | `Carriers.CollageInversion3` and higher stages | `Hopf.Carriers.Canonical`, `Hopf.Carriers.Evaluation` |
| Raw multiplication | `Carriers.CollageOperation`, `Spheres.Hopf` | `Hopf.Cochains.UniformGridMultiplication` |
| Full unit-axis equalities | `Carriers.CollageAxisEvaluation` | `Hopf.Spheres.UnitSections8` and its dependencies |
| Finite real division | `Carriers.CollageRealDivision` | `Hopf.Spheres.Real` |
| Normalization and coherence | `Homotopy.SphericalNormalization`, `Homotopy.SphericalCoherence` | `Hopf.Homotopy.HSpaceNormalization` |
| Hopf family and total sphere | `Homotopy.SphericalEndpoint` | `Hopf.Homotopy.SphericalTranslationHopf`, `Hopf.Spheres.Assembly` |

The generic Agda `NormalizedHopf` module lives under `Hopf.Homotopy`.
Its parameters are dimension-independent. Bounded stage names retain
mathematical heights; checkpoint prefixes have been removed.

## Attribution boundaries

The Cubical modules `Hopf.Homotopy.TranslationHopf` and
`Hopf.Homotopy.ConnectedHSpaceHopf` retain their upstream Cubical Hopf attribution
and license notices. Rocq's final family uses the existing Coq-HoTT Hopf
development. The octonion multiplication convention in `Algebra.OctonionNorm`
explicitly credits Buchholtz–Rijke. The finite grid carriers and full coherent
section comparison are project developments; no claim of novelty is inferred
from that description. See [THIRD-PARTY-NOTICES](../THIRD-PARTY-NOTICES.md).
