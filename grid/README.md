# The finite-grid Hopf construction

One finite multiplication and normalization construction, followed by a common Hopf assembly, gives the following H-spaces and projections in ordinary Rocq/Coq-HoTT and safe one-level Cubical Agda. Each row has specified equivalences at both poles. At an arbitrary base point, the fibre is *merely* equivalent to the indicated sphere. The real case uses division on both elements of the sign sphere. [Rocq declarations](core/ordinary/rocq/project/Spheres/Hopf.v) · [Cubical family and clients](core/cubical/agda/client/Hopf/Tests/Spheres/HopfSpheresClient.agda)

| Case | H-space and model fibre | Projection | Cubical source |
| --- | --- | --- | --- |
| Real | S⁰ | S¹ → S¹ | [Real](core/cubical/agda/src/Hopf/Spheres/Real.agda) |
| Complex | S¹ | S³ → S² | [Complex](core/cubical/agda/src/Hopf/Spheres/Complex.agda) |
| Quaternionic | S³ | S⁷ → S⁴ | [Quaternionic](core/cubical/agda/src/Hopf/Spheres/Quaternionic.agda) |
| Octonionic | S⁷ | S¹⁵ → S⁸ | [Octonionic](shared/src/Hopf/Spheres/Octonionic.agda) |

The [expositional manuscript](core/cubical/docs/MANUSCRIPT.md) explains the construction. The producer traces identify the closed inputs for the sphere operations, unit homotopies, translation equivalences and total-space equivalences. [Rocq producer trace](core/ordinary/rocq/PRODUCERS.md) · [Cubical producer trace](core/cubical/agda/AGDA-PRODUCERS.md) · [Foundations and primitives](core/ordinary/docs/FOUNDATIONS.md)

## Which spheres admit an H-space structure?

The [Hopf-invariant-one supplement](hopf-invariant-one/README.md) proves that a coherent H-space on a pointed sphere has dimension 0, 1, 3 or 7. It uses the grid multiplication on the seven-sphere. [Mathematical guide](hopf-invariant-one/MATHEMATICS.md) · [Clean replay](hopf-invariant-one/evidence/README.md)

## Reproduce the four-row result

For the current optimization checkout, use the [bounded Agda checker](../OPTIMIZATION.md), which includes the [shared Hopf package](shared/README.md). The commands and timings below describe the frozen releases.

The published `uniform-synthetic-hopf-optimized.zip` preserves the original core source layout and bytes. Use Linux or WSL and the pinned tools. From `grid/core/`, run the command for the desired scope. [Rocq pins](core/ordinary/rocq/toolchain-pins.json) · [Agda compiler and builtin hashes](core/cubical/agda/manifest.json)

```sh
ROCQ=/path/to/pinned/rocq python3 BUILD.py rocq
AGDA=/path/to/pinned/agda python3 BUILD.py agda
ROCQ=/path/to/pinned/rocq python3 BUILD.py rocq-with-manuscript
```

The recorded clean laptop runs took **1,000.407 s** for the 375-module Rocq core, **2,007.681 s** for the 782-source Cubical core, and **1,465.163 s** for Rocq including the manuscript supplement. The Rocq timings include recursive kernel checking. The clocks exclude toolchain installation. [Rocq core receipt](core/ordinary/evidence/core-evidence/receipt.json) · [Cubical receipt](core/cubical/optimization-evidence/receipt.json) · [Rocq manuscript receipt](core/ordinary/evidence/retained-receipt.json)

## Supplementary release assets

Each row links to the checked client and the recorded build. Download the named ZIP from the same GitHub Release and extract it into a new directory for a complete build with its pinned dependencies. The supplementary directories in this repository expose selected source files for reading.

| Subject | Public interface and receipt | Source asset | Clean laptop time |
| --- | --- | --- | ---: |
| Ordinary real and complex comparisons, rectangular Clifford families and projective-stage criteria | [Rocq client](rocq-comparisons/client/ComparisonClient.v) · [Receipt](rocq-comparisons/evidence/receipt.json) | `ordinary-research-460-laptop.zip` | 2,566.205 s |
| Cubical comparison of the real and complex families and conditional stable-order results | [Cubical client](cubical-comparisons/supplement/client/AllHopfComparisons.agda) · [Continuous core and supplement clock](cubical-comparisons/combined-evidence/state.json) | `cubical-hopf-comparisons-laptop-20261121.zip` | 2,090.281 s |
| Double joins, dependent horns, heterogeneous clutching and its naturality | [Rocq client](historical-rocq/client/SalvagedAlgebra.v) · [Receipt](historical-rocq/verified/receipt.json) | `historical-rocq-20261121T105105482136Z.zip` | 396.682 s |
| Mapping spaces of pushout products, indexed cellular gluing and finite-torus sections | [Cubical client](historical-agda/client/HistoricalCubicalClient.agda) · [Receipt](historical-agda/verified/receipt.json) | `historical-agda-20261121T101940887309Z.zip` | 131.997 s |
| Integral Thom cup squares, the grid projections and the critical suspension kernel | [Rocq client](rocq-thom/client/ThomKernelClient.v) · [Receipt](rocq-thom/evidence/receipt.json) | `ordinary-thom-kernel-679dca9c6d6e0c29.zip` | 2,421.202 s |
| Thom squares and the critical suspension kernel in Cubical Agda | [Cubical client](cubical-thom/client/CheckHopfResearch.agda) · [Receipt](cubical-thom/evidence/receipt.json) | `shared-hopf-research-cubical-0ccbbbb90ce5e202.zip` | 4,769.218 s |

The Thom results use the stated integral generators and orientations. The critical kernel theorem describes the kernel as the multiples of the Whitehead square, with propositional truncation of the integer witness. Exact order 24 or 240 for the corresponding stable Hopf class requires further geometric input. The externally checked Cubical client is the authority for the scope of the combined Thom archive. [Rocq Thom and kernel types](rocq-thom/client/ThomKernelClient.v) · [Cubical stable-order criteria](cubical-comparisons/supplement/client/Hopf/Comparisons/Order240Client.agda)

Run `ROCQ=/path/to/pinned/rocq python3 build.py` in the unpacked Rocq comparison release, or `AGDA=/path/to/pinned/agda python3 BUILD.py` in the Cubical comparison release. The historical ZIPs contain a `historical-rocq/` or `historical-agda/` directory. Run `python3 build.py --rocq /path/to/pinned/rocq` or `python3 build.py --agda /path/to/pinned/agda` from inside that directory.

For the Rocq Thom release, run `python3 build.py --rocq /path/to/pinned/rocq --work-parent . --jobs 3`. For its Cubical counterpart, run `python3 build.py --runtime /path/to/pinned/agda/runtime --output ./evidence-clean`. The release asset `grid-thom-kernel-laptop-evidence.zip` contains both original sets of logs, resource samples and terminal receipts. The other assets contain their own build evidence.
