# Note from the maintainer

This is a LLM-generated formalization resulting from a personal experiment with recent models on an OpenAI Pro 10x subscription. The overall goal was to compute the third and seventh stable homotopy groups of spheres synthetically, but as of today (30/11/2026) only two partial results have been constructed: BS³ and S⁷ as an H-space. Over repeated independent runs from zero, the models consistently converged on the same two kinds of construction: the grid-based one, upon asking to construct an octonionic Hopf fibration or an H-space structure on the 7-sphere; and the binary octahedral one, upon asking to construct a delooping of the 3-sphere.

Note that an associator extracted from the delooping suffices to construct the H-space on S⁷ by the Cayley-Dickson procedure following a variation of the synthetic Cayley-Dickson construction in [Buchholtz & Rijke, 2018](https://doi.org/10.21136/HS.2018.02), so one obtains two different ways to arrive at the octonionic Hopf fibration. An additional comparison with the quaternionic construction developed in that article with the one induced from BS³ is included as one of the supplements, which allows for a uniform construction of all four Hopf fibrations by repeated Cayley-Dickson doubling. In both cases a single prompt in "/goal" mode has been sufficient to obtain a complete formalized construction and check it.

A human-written account of all constructions is in preparation. Asking directly for the stable stems, for the relevant K-theory fragment, or for the delooping of U(∞) has given no useful results thus far.

I have now learned that there is a classical precedent of the second approach in [Dwyer et al., 1987](https://doi.org/10.1007/BFb0083002), although the current LLM-generated manuscripts do not cite it, and that there is an earlier construction of a synthetic delooping of S³ due to [J. Yang, 2026](https://github.com/wxkj99/s3-delooping), formalized in Agda. Although it is not explicitly established in the linked repository, Yang's delooping can also be shown to lead to an H-space structure on S⁷ through the same generic doubling construction. The constructions seem structurally similar, so it could be interesting to construct a comparison between both deloopings, or try to combine both approaches into a further simplified construction.

A further detour when trying to avoid K-theory ended up producing a synthetic proof of Hopf invariant one, for the moment only in Agda. The proof is unoptimized, as it took about 4 hours on my environment. The Steenrod square machinery that has been developed would permit computing the 2-primary part of the stable stems, but further work would be needed for a complete computation at every prime.

-----

# Synthetic Hopf fibrations in Rocq and Cubical Agda

This repository contains two synthetic constructions. The finite-grid development builds the four sphere H-spaces and their Hopf fibrations through one dimension-parameterized construction. The delooping development constructs a pointed BS³, compares its quaternionic multiplication with a selected Cayley–Dickson product and constructs the resulting octonionic Hopf fibration.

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
- [Thom squares and suspension kernels in Rocq](bs3/supplements/rocq-thom/README.md) and [Cubical Agda](bs3/supplements/agda-thom/README.md) explain the results for the actual projections. Their cup-squares use the generators specified by the Thom construction. The stable orders 24 and 240 of the chosen classes remain open in this development.
- [Hopf-invariant-one supplement in safe Cubical Agda](grid/hopf-invariant-one/README.md) classifies the dimensions of H-space spheres and includes its source-only laptop replay (13,285.241 s).

## Verification and reuse

The primary releases use ordinary Coq-HoTT in Rocq and safe one-level Cubical Agda. Each build records its compiler and source pins, proof dependencies, public clients, and the relevant foundations and kernel or type-checking evidence. The release notes give the scope and timings of distinct laptop runs. The ZIP downloads preserve the frozen build inputs and full receipts. [Verification and release notes](RELEASE-NOTES.md) · [Toolchains](TOOLCHAINS.md) · [Release asset hashes](SHA256SUMS)

Original project sources are MIT licensed, with attribution to Hopf library contributors. The project notice documents the use of OpenAI’s Codex and Chat agents. Upstream libraries retain their own licenses and credits. [License](LICENSE) · [Provenance](NOTICE.md)

The published verification records use neutral workstation and server account names. [Publication and digest correspondence](PUBLICATION.md)
