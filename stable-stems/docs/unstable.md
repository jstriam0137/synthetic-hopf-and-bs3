# Unstable groups of spheres

`UnstableClient.agda` collects closed theorems for positive-dimensional spheres and positive homotopy degrees. Its group `π'Gr m (S₊∙ n)` is πₘ₊₁(Sⁿ). The entries below give πₙ₊d(Sⁿ) for **0 ≤ d ≤ 7**. Write Cₘ for ℤ/m and C₂² for C₂ × C₂. Every entry in this range is proved.

| n | d = 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| 1 | ℤ | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | ℤ | ℤ | C₂ | C₂ | C₁₂ | C₂ | C₂ | C₃ |
| 3 | ℤ | C₂ | C₂ | C₁₂ | C₂ | C₂ | C₃ | C₁₅ |
| 4 | ℤ | C₂ | C₂ | ℤ × C₁₂ | C₂² | C₂² | C₂₄ × C₃ | C₁₅ |
| 5 | ℤ | C₂ | C₂ | C₂₄ | C₂ | C₂ | C₂ | C₃₀ |
| 6 | ℤ | C₂ | C₂ | C₂₄ | 0 | ℤ | C₂ | C₆₀ |
| 7 | ℤ | C₂ | C₂ | C₂₄ | 0 | 0 | C₂ | C₁₂₀ |
| 8 | ℤ | C₂ | C₂ | C₂₄ | 0 | 0 | C₂ | ℤ × C₁₂₀ |
| ≥ 9 | ℤ | C₂ | C₂ | C₂₄ | 0 | 0 | C₂ | C₂₄₀ |

Beyond the table, `ten-two` also gives π₁₀(S²) ≅ C₁₅. Higher stems in general remain outside this calculation.

## Proof guide

`below` proves vanishing in all positive degrees below the diagonal. The diagonal is the library degree theorem. For n ≥ d + 2 the table uses the existing stable range theorems. Existing special cases include π₃(S²), π₅(S³), π₆(S³), π₇(S⁴), π₁₁(S⁶), π₁₄(S⁷) and π₁₅(S⁸).

`UnstableHopf` identifies πₖ(S³) with πₖ(S²) for k ≥ 3. `UnstableQuaternion` splits πₖ(S⁴) as πₖ(S⁷) × πₖ₋₁(S³) for k ≥ 2 by postcomposition and suspension. In particular `twelve-four` identifies π₁₂(S⁴) with π₁₁(S³). `UnstableEta` detects successive η-products in π₇(S³) and π₈(S³) and proves each generates a group of order two. `UnstableFive` shows that suspension induces an isomorphism on the quaternionic summand in degrees eight and nine, giving π₉(S⁵) and π₁₀(S⁵).

`UnstableOctonion` identifies π₁₄(S⁸) with π₁₃(S⁷) by the connecting homomorphism. The client uses the BS³ projection and `MarkedSixth.nonzero` to obtain C₂, with 1 sent to the boundary of ν². This requires no odd-primary generator test.

`UnstableSixImage` bounds the images of one and two suspensions into π₁₄(S⁷) by 60 and 30. In `UnstableRim`, a missed generator forces a nonzero James boundary. Since the relative group has at most two elements, its inclusion vanishes. `UnstableSixMono` applies this twice, proving π₁₂(S⁶) and π₁₁(S⁵) are both C₂. In particular [ι₆,ι₆]η₁₁ vanishes, and hence so does its composite with η₁₂. This makes π₁₃(S⁶) → π₁₄(S⁷) injective.

`UnstableSixty` combines this injectivity with known desuspensions of doubles. It gives π₁₃(S⁶) ≅ C₆₀ and removes the remaining two-torsion ambiguity in `UnstableTen`. The latter step gives π₁₀(S³) ≅ π₁₁(S⁴) ≅ C₁₅. `UnstableFiveMono` shows that the previous suspension is also injective by factoring through the vanishing group π₁₂(S⁸). `UnstableThirty` obtains π₁₂(S⁵) ≅ C₃₀. In these coordinates the successive suspensions C₃₀ → C₆₀ → C₁₂₀ each send 1 to 2.

## The last third-order group

Write F for the homotopy fibre of the collapse J₂(S⁴) → S⁸. The proof of `nine-three` uses two exact sequences.

* `UnstableNineBoundary` gives C₃ ↪ π₁₀(S⁴) ↠ π₁₀(F). The relative bottom collapse has an integral degree in dimension eleven. The nonzero boundary at degree one and the degree-three lift give its image order three.
* `UnstableFibre` and `UnstableJamesImage` give C₂₄ → π₁₀(F) → C₂ → 0. The kernel of the first map consists precisely of the elements killed by 2.

`UnstableNineAlgebra` combines the two sequences with the quaternionic splitting π₁₀(S⁴) ≅ C₂₄ × π₉(S³). A finite-family bound of 72 and a detected element with nonzero double yield π₉(S³) ≅ C₃. The circle and quaternionic comparisons then give `nine-two` and `ten-four`.
