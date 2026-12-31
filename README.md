# Note from the maintainer (31/12/2026)

The original goal of this experiment was a formalized synthetic computation of the third and seventh stable homotopy groups of spheres in homotopy type theory, with specified generators.

A desired prerequisite was a synthetic construction of the octonionic Hopf fibration, which was completed in the first release from 29/11/2026 through two different routes: one of them based on a uniform grid construction, and the other one based on a delooping of S^3. Both of them were achieved by respective single prompts in /goal mode. An earlier account is [here](https://github.com/jstriam0137/synthetic-hopf-and-bs3/blob/cffe8b913f27b013c029a92903ef7008e784ae6a/README.md). As an interesting spin-off, the Hopf invariant one theorem was proven synthetically in the second release from 3/12/2026, following three such prompts to the same model and an organizational session in chat.

The original goal was finally achieved 12/12/2026 by heavy use of GPT Pro 6 in chat; the other stable stems from 2 to 7 and all corresponding unstable groups were then obtained almost "for free". Further sessions with Astra 6.3 in Codex have extended the constructions to stems up to 20 (just detruncating of the group equivalence in that 20th stem has been an order of magnitude more difficult than everything else), as well as their unstable diagonals. All equivalences are constructive; an extension of the grid method that uses Clifford multiplication instead of octonionic multiplication can in theory be used to obtain specified generators of the image of J, but the construction become quite costly as dimension increases so it was ultimately discarded as an approach. Additionally, a cute less-known extension of the Hopf invariant theorem that in a sense covers all equational theories, not just H-spaces, has been proven as a supplement.

At the moment there are no plans to extend the work much further under the current approach. Any next updates will focus on readability and on organizing and separating the work so far into useful mathematical slices, which can then hopefully be reused for other projects.

# Synthetic Hopf fibrations and the stable stems through degree twenty

The [Cubical Agda proofs](stable-stems/README.md) compute **πₙ₊ₛ(Sⁿ) for every n ≥ 1 and 0 ≤ s ≤ 20**. The tables cover stems [0–9](stable-stems/through-nine/UNSTABLE.md), [10–11](stable-stems/through-eleven/UNSTABLE.md), [12–13](stable-stems/through-thirteen/UNSTABLE.md) and [14–20](stable-stems/through-twenty/UNSTABLE.md). The last calculation also gives π₂₃(S²) ≅ (ℤ/2)².

[Summary.agda](Summary.agda) states the four H-space constructions, the H-space classification of spheres, the delooping of S³, the octonionic fibration and the group calculations using only Cubical library imports. [Verification.agda](Verification.agda) collects the proofs. The [group description](stable-stems/through-twenty/statements/SphereClassification.agda) computes directly from the stem and the sphere dimension. Every entry through stem 20 now has an explicit equivalence. See [how to read and check the statements](SUMMARY.md).

| Stem s | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Stable group | ℤ | ℤ/2 | ℤ/2 | ℤ/24 | 0 | 0 | ℤ/2 | ℤ/240 | (ℤ/2)² | (ℤ/2)³ | ℤ/6 | ℤ/504 | 0 | ℤ/3 |
| Generators | degree | η | η² | ν | — | — | ν² | σ | ν̄, ση | ν³, ση², μ | μη + β₁ | d + E⁸x(w) + t | — | α₁β₁ |

| Stem s | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---|---|---|---|---|---|---|
| Stable group | (ℤ/2)² | ℤ/480 × ℤ/2 | (ℤ/2)² | (ℤ/2)⁴ | ℤ/8 × ℤ/2 | ℤ/264 × ℤ/2 | ℤ/24 |

The stable range starts at n = s + 2. In [degrees zero through seven](stable-stems/client/StableStemsThroughSeven.agda), σ comes from the octonionic projection S¹⁵ → S⁸ constructed from BS³. The [Rocq supplement to BS³](bs3/supplements/rocq-stems/README.md) independently computes the first two stable stems with their marked generators.

In [degree eight](stable-stems/through-nine/src/EighthClassification.agda), ν̄ is the unique member of ⟨ν, η, ν⟩. In [degree nine](stable-stems/through-nine/README.md), any low Moore representative μ₃ gives μ = E⁸μ₃ and a marked isomorphism. The [Toda bracket ⟨η, 2, 8σ₂⟩](stable-stems/through-nine/src/MooreToda.agda) consists of all four indecomposable classes. This description is independent of the choice of μ₃.

In [degree ten](stable-stems/through-eleven/src/TenthComplete.agda), μη and β₁ have coordinates 3 and 4 modulo 6. The [eleventh stem](stable-stems/through-eleven/README.md) combines classes of orders 8, 9 and 7. A choice of Toda member d and corrected cubic lift w specifies a generator. For every choice, 252 times this generator equals μη². [The simultaneous construction](stable-stems/through-thirteen/src/RimProjection.agda) now supplies actual group equivalences in degrees nine and eleven.

[Stem twelve](stable-stems/through-thirteen/src/StemComplete.agda) vanishes. In [stem thirteen](stable-stems/through-thirteen/src/ThirteenComplete.agda) the generator α₁β₁ has order three. In [stem fourteen](stable-stems/through-twenty/src/FourteenSelected.agda), σ² and κ give a basis. The [guide to stems 14–20](stable-stems/through-twenty/README.md) describes the marked generators, their images in the truncated sphere spectrum and the unstable diagonal calculations. In particular ν\* generates the order-eight summand in stem 18. The [chosen generator g in stem 20](stable-stems/through-twenty/TWENTY.md) satisfies 12g = κν².

## Equational theories on spheres

[Taylor’s theorem](taylor/README.md) concerns all systems of finitary equations, including infinite families. If the equations hold up to homotopy on Sⁿ with n outside {0, 1, 3, 7}, then they admit a two-element model in which each operation is a projection or the same constant. The [Agda theorem](taylor/SphereLaws.agda) constructs this model from the sphere operations.

## Hopf fibrations

There are two synthetic constructions of the octonionic Hopf fibration. The finite-grid development builds the four sphere H-spaces and their Hopf fibrations through one dimension-parameterized construction. The delooping development constructs a pointed BS³, compares its quaternionic multiplication with a selected Cayley–Dickson product and constructs the resulting octonionic Hopf fibration.

| H-space and model fibre | Hopf projection |
| --- | --- |
| S⁰ | S¹ → S¹ |
| S¹ | S³ → S² |
| S³ | S⁷ → S⁴ |
| S⁷ | S¹⁵ → S⁸ |

In the uniform construction the family has specified polar fibre equivalences and a total-space equivalence with the indicated sphere. The general fibre equivalence with the model sphere is propositionally truncated.

## Explore the proofs

- [Notation and proof guide](NOTATION.md) explains the sphere indices, the two seventh-stem coordinates and the Toda brackets. See [consolidation](CONSOLIDATION.md) and [shared proofs](SHARED-PROOFS.md) for changes to earlier imports.
- [Read the manuscripts](manuscripts/README.md) gives the two short research articles, their LaTeX sources and the extended technical exposition.
- [Finite-grid constructions and supplements](grid/README.md) gives the endpoints, producer traces, and checked cohomological, projective and comparison results.
- [BS³, the projective towers and octonionic Hopf projection](bs3/README.md) links directly to the public Rocq and Cubical clients and the build commands.
- [Maximal torus and quaternionic cells](bs3/supplements/torus-cells/README.md) gives the Rocq map from K(ℤ,2) to BS³, its marked S² fibre, and the sphere quotients of successive stages of the quaternionic projective tower.
- [Thom squares and suspension kernels in Rocq](bs3/supplements/rocq-thom/README.md) and [Cubical Agda](bs3/supplements/agda-thom/README.md) explain the results for the actual projections. Their cup-squares use the generators specified by the Thom construction. The [stable-stems proofs](stable-stems/README.md) give orders 24 and 240 for the specified BS³ constructions.
- [Hopf-invariant-one supplement in safe Cubical Agda](grid/hopf-invariant-one/README.md) classifies the dimensions of H-space spheres and includes the original source-only replay.

## Verification and reuse

Start with the [Agda build instructions](stable-stems/README.md#reproduce-the-stem-calculation), [Taylor replay](taylor/README.md#verification-and-replay) or [Rocq replay](bs3/supplements/rocq-stems/README.md#replay). The verification records distinguish the [cold stem base](stable-stems/docs/cold-summary.json) from the [degree 8–9 check](stable-stems/through-nine/receipt.json), [degree 10–11 check](stable-stems/through-eleven/receipt.json), [degree 12–13 and partial degree 14 check](stable-stems/through-thirteen/receipt.json), [stems 14–20 and the summary](SUMMARY.md) and [Taylor check](taylor/receipt.json), which reused checked dependencies. See also the [Rocq kernel checks](bs3/supplements/rocq-stems/receipt.json).

The [optimization guide](OPTIMIZATION.md) covers the earlier grid, delooping and Hopf-invariant-one developments. The [toolchain notes](TOOLCHAINS.md), [earlier release notes](RELEASE-NOTES.md) and [asset hashes](SHA256SUMS) describe those archived inputs. Some archived manuscripts and verification records preserve relative links into their original source trees. Use the guides above to navigate the current sources.

## Background and attribution

This project grew out of experiments with language models in synthetic homotopy theory. The formalizations and manuscripts were developed with OpenAI’s Codex and Chat agents. The [maintainer’s earlier account](https://github.com/jstriam0137/synthetic-hopf-and-bs3/blob/cffe8b913f27b013c029a92903ef7008e784ae6a/README.md) describes the project before the stem calculations.

The delooping supplies an associator for a variation of the synthetic Cayley–Dickson construction of [Buchholtz and Rijke (2018)](https://doi.org/10.21136/HS.2018.02). For a classical precedent and an earlier synthetic delooping of S³, see [Dwyer et al. (1987)](https://doi.org/10.1007/BFb0083002) and [J. Yang (2026)](https://github.com/wxkj99/s3-delooping).

The original project sources are MIT licensed with attribution to Hopf library contributors. Upstream libraries retain their own licenses and credits. [License](LICENSE) · [Provenance](NOTICE.md) · [Publication and digest correspondence](PUBLICATION.md)
