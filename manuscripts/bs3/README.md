# The original construction of BS³

[A synthetic delooping of the 3-sphere](CONSTRUCTION.md) is the original project exposition. It constructs a family over a pointed type with contractible total space and base fibre S³, and deduces the pointed equivalence ΩBS³ ≃ S³. Later sections develop the marked comparison with the Cayley–Dickson multiplication and the quaternionic projective stages.

The file is reproduced byte-for-byte from `test2_ast62/CONSTRUCTION.md` in the primary bundle. Checkpoint 059 contains the identical file at `reference/bs3-rocq/CONSTRUCTION.md`. Its SHA-256 is `742e227c4f9e7b0f141125f4ac3e18cddafb55b3a2e0555565689a005b8898b4`. Relative links and measurements within the historical text refer to that source tree. The links below point into the published tree.

| Subject | Checked public declarations |
| --- | --- |
| Delooping, projective tower and induced Hopf fibration | [Rocq client](../../bs3/rocq/review/Reference.v) |
| Chosen nullhomotopy of the attaching composite and the selected product comparison | [Rocq client](../../bs3/rocq/review/Selected.v) |
| Marked octonionic projection after three doublings | [Cubical client](../../bs3/agda/client/ThirdProjectionClient.agda) |
| Maximal torus K(ℤ,2) → BS³ with marked S² fibre, and successive projective cell quotients | [Rocq client](../../bs3/supplements/torus-cells/clients/TorusAndCells.v) |
| Integral classes on the Hopf attachments and their cup-squares | [Rocq client](../../bs3/supplements/rocq-thom/source/client/BS3SphericalConsequences.v) · [Cubical plane classes](../../bs3/supplements/agda-thom/BS3PlaneClasses.agda) |

The earlier partial recursive-check count in the construction notes is historical. The released Rocq core passed the stock VM-disabled recursive check at seven roots, and the torus and cell-quotient client passed its own downstream replay. [Release receipts and scope](../../RELEASE-NOTES.md)
