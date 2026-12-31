# Homotopy groups of spheres in stems 14–20

Read down column *s* for πₙ₊ₛ(Sⁿ). The entries are invariant factors. For example, 24·2³ means ℤ/24 × (ℤ/2)³. The integer summand ℤ has infinite order. Bold entries mark the first stable sphere, n = s + 2. A dash means the stable entry above repeats.

All the equivalences are explicit. The [Agda statements](../../Summary.agda) keep the factor order used by each proof. The table combines coprime factors for readability.

| n ∖ s | [14](statements/VerifyFourteen.agda) | [15](statements/VerifyFifteen.agda) | [16](statements/VerifySixteen.agda) | [17](statements/VerifySeventeen.agda) | [18](statements/VerifyEighteen.agda) | [19](statements/VerifyNineteen.agda) | [20](statements/VerifyTwenty.agda) |
|---|---|---|---|---|---|---|---|
| 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 6 | 30 | 30 | 6·2 | 12·2² | 12·2² | 132·2 |
| 3 | 30 | 30 | 6·2 | 12·2² | 12·2² | 132·2 | 2² |
| 4 | 2520·6·2 | 30 | 6²·2 | 24·12·4·2² | 120·12·2⁵ | 132·2⁵ | 2⁶ |
| 5 | 6·2 | 30·2 | 2² | 4·2² | 24·2² | 264·2 | 6·2² |
| 6 | 12·2 | 60·6 | 504·2² | 2⁴ | 24·6·2 | 1056·8 | 480·12 |
| 7 | 24·4 | 120·2³ | 2⁴ | 2⁴ | 24·2 | 264·2 | 24 |
| 8 | 240·24·4 | 120·2⁵ | 2⁷ | 6·2⁴ | 504·24·2 | 264·2 | 24·3 |
| 9 | 16·4 | 240·2³ | 2⁴ | 2⁴ | 24·2 | 264·2 | 24 |
| 10 | 16·2 | 240·2² | 240·2 | 2³ | 24·2² | 264·6 | 504·24 |
| 11 | 16·2 | 240·2 | 2 | 2³ | 8·4·2 | 264·2³ | 24·2² |
| 12 | 48·4·2 | 240·2 | 2 | 2⁴ | 480·4²·2 | 264·2⁵ | 24·2⁵ |
| 13 | 16·2 | 480·2 | 2 | 2⁴ | 8²·2 | 264·2³ | 24·2³ |
| 14 | 8·2 | 480·2 | 24·2 | 2⁴ | 8²·2 | 264·4·2 | 240·24 |
| 15 | 4·2 | 480·2 | 2³ | 2⁵ | 8²·2 | 264·2² | 24 |
| 16 | **2²** | ℤ·480·2 | 2⁴ | 2⁶ | 24·8²·2 | 264·2² | 24 |
| 17 | — | **480·2** | 2³ | 2⁵ | 8²·2 | 264·2² | 24 |
| 18 | — | — | **2²** | ℤ·2⁴ | 8·4·2 | 264·2 | 24·12 |
| 19 | — | — | — | **2⁴** | 8·2² | 264·2 | 24·2 |
| 20 | — | — | — | — | **8·2** | ℤ·264·2 | 24·2² |
| 21 | — | — | — | — | — | **264·2** | 24·2 |
| 22 | — | — | — | — | — | — | **24** |

For instance, π₃₂(S¹²) has one cyclic factor of order 24 and five factors of order two. The [splitting on S¹⁸](src/TwentyRimIntegral.agda) identifies π₃₈(S¹⁸) with ℤ/12 × π₂₀ˢ. The [choice of generator](TWENTY.md) identifies the stable factor with ℤ/24.

The [next calculation](statements/VerifyTwentyOne.agda) gives π₂₃(S²) ≅ (ℤ/2)² with a specified equivalence. It uses the Hopf shift from π₂₃(S³).

[Proof guide](README.md) · [Earlier tables](../through-thirteen/UNSTABLE.md) · [Computable group descriptions](statements/SphereClassification.agda)
