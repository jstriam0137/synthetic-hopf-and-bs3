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

## Verification and reuse

The primary releases use ordinary Coq-HoTT in Rocq and safe one-level Cubical Agda. Each build records its compiler and source pins, proof dependencies, public clients, and the relevant foundations and kernel or type-checking evidence. The release notes give the scope and timings of distinct laptop runs. The ZIP downloads preserve the frozen build inputs and full receipts. [Verification and release notes](RELEASE-NOTES.md) · [Toolchains](TOOLCHAINS.md) · [Release asset hashes](SHA256SUMS)

Original project sources are MIT licensed, with attribution to Hopf library contributors. The project notice documents the use of OpenAI’s Codex and Chat agents. Upstream libraries retain their own licenses and credits. [License](LICENSE) · [Provenance](NOTICE.md)

The published verification records use neutral workstation and server account names. [Publication and digest correspondence](PUBLICATION.md)
