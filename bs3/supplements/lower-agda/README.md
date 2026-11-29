# Lower projective towers in Cubical Agda

With the pinned Agda 2.9.0 runtime installed, unpack the internal source bundle and run `python3 build.py --runtime /path/to/agda/runtime` on Linux. The directory must contain the pinned `agda` binary and `data`. The driver verifies hashes, copies sources to a fresh directory, checks the external client with safe one-level Cubical Agda, compares the compiler's complete import graph with the manifest and records the audit and resource measurements under `runs/`. Installation of the runtime is excluded.

| Declaration | Content |
| --- | --- |
| `LowerProjectiveTowers.Real` and `.Complex` | Iterated fibrewise joins of the universal path torsor over the universe of two-element types and over K(ℤ,2). Their principal totals are Sⁿ and S²ⁿ⁺¹. The pointed colimits are the respective bases. |
| `ProjectiveLineClassifier.Line.classifier` | For every pointed type, the line is the suspension of its loop space. In its two charts the projection to the base is evaluation on the meridian. The chart calculation retains both pole paths. |
| `LowerLineComparisons.real-cover`, `.real-clutch-calibration` | The real line is the double cover with swap monodromy. Its two clutch translations compute the actual sign multiplication. |
| `LowerCayleyDickson.agrees`, `.family`, `.first-Chern-number` | Doubling the empty imaginaroid gives circle rotation. The comparison uses the two unit axes and wedge connectivity into the sets of circle paths. The Hopf family of this operation is the pullback of the oriented universal line with Chern number +1. |
| `LowerLineComparisons.complex-over-base`, `.complex-first-Chern` | The actual first complex projective-stage projection agrees over S² with the doubled projection after the displayed equivalence on S³. Its signed Chern number is +1. |
| `IteratedLowerDouble.next-product`, `.next-left`, `.next-right`, `.families`, `.over-base` | The next doubling uses the operation obtained from the first double. Dependent transport carries the chosen circle conjugation, units and associator. This gives equality with the existing selected quaternionic family and a square of its S⁷ → S⁴ projections. |

The constructions use the libraries' Bool and circle as S⁰ and S¹. The loop of the two-element universe corresponding to the marked unit is the identity. The nonidentity loop computes Boolean negation. Arbitrary principal fibres have **merely** spherical coordinates. The first-stage family comparisons use actual fibre equivalences. The projective bases at higher stages are the join model. StandardProjectiveClient checks the comparison with the independent real tower at every stage, including the successor inclusions, tautological families and pointed colimit. It compares the second complex stage and its line inclusion with Cubical's projective plane, and supplies the equivalence to the plane used in the Hopf invariant computation.

The package reuses the original notices for Cubical Agda and the synthetic geometry sources. Their upstream review and licensing decisions are in `notices/`. The rank-one sources are from the project's November 28 supplement. This is an internal verification bundle. Public redistribution of the project sources remains subject to the rights holder's license.

LoopProductClient identifies concatenation in the two lower loop spaces with the actual sign and doubled-circle multiplications.
