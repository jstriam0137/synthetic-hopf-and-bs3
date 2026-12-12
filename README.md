# Synthetic Hopf fibrations and the first seven stable stems

The [Cubical Agda development](stable-stems/README.md) computes πₙ₊ₛ(Sⁿ) for n ≥ 1 and 0 ≤ s ≤ 7. The [Rocq supplement to BS³](bs3/supplements/rocq-stems/README.md) independently computes the first and second stable stems and identifies the images of their generators.

| Stem s | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Stable group | ℤ | ℤ/2 | ℤ/2 | ℤ/24 | 0 | 0 | ℤ/2 | ℤ/240 |
| Marking | degree | η | η² | ν | — | — | ν² | σ |

The stable range here begins at n = s + 2. The markings specify the images of 1 under the group isomorphisms. In degree seven, σ is the stabilization of the octonionic projection S¹⁵ → S⁸ obtained from BS³.

* [Stable statements in Agda](stable-stems/client/StableStemsThroughSeven.agda) and [theorems in Rocq](bs3/supplements/rocq-stems/LowStems.v) give the group calculations and marked classes.
* [Unstable table](stable-stems/docs/unstable.md) lists the exceptions to the stable values and links to the [unstable statements](stable-stems/client/UnstableClient.agda).
* [Notation and proof guide](NOTATION.md) explains the indexing conventions, the two seventh-stem coordinates and the proof modules. For changes to imports see [consolidation](CONSOLIDATION.md) and [shared proofs](SHARED-PROOFS.md).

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

- [Read the manuscripts](manuscripts/README.md) gives the two short research articles, their LaTeX sources and the extended technical exposition.
- [Finite-grid constructions and supplements](grid/README.md) gives the endpoints, producer traces, and checked cohomological, projective and comparison results.
- [BS³, the projective towers and octonionic Hopf projection](bs3/README.md) links directly to the public Rocq and Cubical clients and the build commands.
- [Maximal torus and quaternionic cells](bs3/supplements/torus-cells/README.md) gives the Rocq map from K(ℤ,2) to BS³, its marked S² fibre, and the sphere quotients of successive stages of the quaternionic projective tower.
- [Thom squares and suspension kernels in Rocq](bs3/supplements/rocq-thom/README.md) and [Cubical Agda](bs3/supplements/agda-thom/README.md) explain the results for the actual projections. Their cup-squares use the generators specified by the Thom construction. The [stable-stems proofs](stable-stems/README.md) give orders 24 and 240 for the specified BS³ constructions.
- [Hopf-invariant-one supplement in safe Cubical Agda](grid/hopf-invariant-one/README.md) classifies the dimensions of H-space spheres and includes the original source-only replay.

## Verification and reuse

For the stems, follow the [Agda build instructions](stable-stems/README.md#reproduce-the-stem-calculation) or the [Rocq replay instructions](bs3/supplements/rocq-stems/README.md#replay). The [Agda cold build](stable-stems/docs/cold-summary.json) and the [Rocq kernel checks](bs3/supplements/rocq-stems/receipt.json) record the sources and the scope of each run.

The [optimization guide](OPTIMIZATION.md) covers the earlier grid, delooping and Hopf-invariant-one developments. The [toolchain notes](TOOLCHAINS.md), [earlier release notes](RELEASE-NOTES.md) and [asset hashes](SHA256SUMS) describe those archived inputs. Some archived manuscripts and verification records preserve relative links into their original source trees. Use the guides above to navigate the current sources.

## Background and attribution

This project grew out of experiments with language models in synthetic homotopy theory. The formalizations and manuscripts were developed with OpenAI’s Codex and Chat agents. The [maintainer’s earlier account](https://github.com/jstriam0137/synthetic-hopf-and-bs3/blob/cffe8b913f27b013c029a92903ef7008e784ae6a/README.md) describes the project before the stem calculations.

The delooping supplies an associator for a variation of the synthetic Cayley–Dickson construction of [Buchholtz and Rijke (2018)](https://doi.org/10.21136/HS.2018.02). For a classical precedent and an earlier synthetic delooping of S³, see [Dwyer et al. (1987)](https://doi.org/10.1007/BFb0083002) and [J. Yang (2026)](https://github.com/wxkj99/s3-delooping).

The original project sources are MIT licensed with attribution to Hopf library contributors. Upstream libraries retain their own licenses and credits. [License](LICENSE) · [Provenance](NOTICE.md) · [Publication and digest correspondence](PUBLICATION.md)
