# First public research release

This release contains checked constructions of the four Hopf fibrations and a separate delooping of S³ with its selected quaternionic comparison. It also includes the lower projective constructions, Thom cup-squares, and critical suspension-kernel results. The following times are for separate laptop runs with the pinned toolchains already installed.

| Checked scope | Time | Validation |
| --- | ---: | --- |
| Finite-grid Rocq core | 1,000.407 s | Four public cases and recursive kernel checking |
| Finite-grid Cubical core | 2,007.681 s | Clean source build of all four cases |
| BS³ Rocq core | 4,432.241 s | 1,013 modules, two external clients, stock VM-disabled recursive check on seven roots |
| BS³ Cubical core and three doublings | 2,957.227 s | Zero initial interfaces, including the selected third projection |
| BS³ Rocq downstream supplements | 2,780.633 s | 38 additional modules over the previously checked core, 1,048 objects recursively checked |
| BS³ Cubical Thom and suspension supplement | 631.617 s | Source-only replay, including the requisite Cubical and project modules |
| Lower projective Rocq comparison | 100.474 s | 173 modules with VM-enabled recursive checking |
| Lower projective Cubical comparison | 113.991 s | Source-only check of the standalone loop-product client and its dependencies |
| BS³ maximal torus and quaternionic projective cells, Rocq | 1,722.783 s | Five sources over the validated core, seven declarations in the external client, 821 objects recursively checked with VM disabled |

Each Rocq downstream supplement was timed after the validated core build. A continuous two-hour replay covering the core and all supplements together has yet to be established. The two core constructions have distinct multiplication data. Identifying the finite-grid product with the selected historical product and identifying the stable homotopy generators of orders 24 and 240 remain research questions. The independent server replay of the finite-grid associator has a separate verification record and falls outside this release.

## Download index

| Development | Release ZIPs |
| --- | --- |
| Two revised research articles, extended technical exposition and editable sources | `synthetic-hopf-manuscripts-20261129.zip` |
| Uniform four-case grid construction in Rocq and Cubical Agda | `uniform-synthetic-hopf-optimized.zip` |
| Grid comparison supplements, including real and complex comparisons, projective-stage criteria in Rocq and conditional stable-order results in Agda | `ordinary-research-460-laptop.zip`, `cubical-hopf-comparisons-laptop-20261121.zip` |
| Historical lemmas on joins, horns and clutching (Rocq), pushout products, gluing and finite-torus sections (Agda) | `historical-rocq-20261121T105105482136Z.zip`, `historical-agda-20261121T101940887309Z.zip` |
| Grid Thom cup-squares and critical suspension kernels | `ordinary-thom-kernel-679dca9c6d6e0c29.zip`, `shared-hopf-research-cubical-0ccbbbb90ce5e202.zip` |
| Verification evidence for both grid Thom builds | `grid-thom-kernel-laptop-evidence.zip` |
| BS³ delooping and selected comparison in Rocq | `bs3-ordinary-rocq-9.0.1-20261129-verified.zip` |
| BS³ delooping and three successive Cayley–Dickson doublings in Cubical Agda | `bs3-cubical-three-doublings-20261129.zip` |
| Lower projective stages, signed Hopf and doubling comparisons | `lower-projective-rocq-20261129.zip`, `lower-projective-cubical-20261129.zip` |
| BS³ downstream laws, Cayley-plane cohomology, Thom and suspension results in Rocq, and the Cubical Thom, plane-class and suspension results | `bs3-ordinary-rocq-supplements-20261129.zip`, `bs3-cubical-thom-suspension-20261129.zip` |
| Maximal torus and marked fibre, projective cell quotients, classifier fibres, connectivity and truncations in Rocq | `bs3-rocq-torus-cells-20261129.zip` |

Every downloadable archive is identified in [SHA256SUMS](SHA256SUMS). Source and licensing details for the individual packages are indexed under the [grid construction](grid/README.md) and [delooping construction](bs3/README.md).
