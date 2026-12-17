# Consolidation and migration

This development builds on the verified integrated December 12 sources. The earlier optimization receipts, notices and historical release checksums refer to their original inputs. Use the current [stem manifest](stable-stems/sources.json), [cold build record](stable-stems/docs/cold-summary.json) and [build instructions](stable-stems/README.md) for this version.

The extension, provenance and integration records describe earlier steps. They can name modules that have since been consolidated. Follow the [first migration map](stable-stems/consolidation.json) and then the [Whitehead replacements](SHARED-PROOFS.md#whitehead-squares) to find current proofs.

## Finding a proof

The nineteen stem clients retain their public statements. Start with [the stable statements](stable-stems/client/StableStemsThroughSeven.agda), [the marked class in degree seven](stable-stems/client/MarkedSeventh.agda) and [the unstable groups](stable-stems/client/UnstableClient.agda). The stable group isomorphism and the identification of the specified generator are distinct results.

* [Primary bounds](stable-stems/src/StemSeven/PrimaryBounds.agda) derives the bounds at two and three and the lower bound of 240. The projection-dependent part shares one pair of parameters in `Bounds`. This replaces checkpoints 10–13.
* [The group calculation](stable-stems/src/StemSeven/PrimaryAssembly.agda) constructs the candidate, computes its primary coordinates and proves the upper bound. The parameterized calculation now occupies one section covering the former checkpoints 14–20. The [entry point](stable-stems/src/StemSeven/SeventhStem.agda) uses `FromProjection`.
* [The James argument](stable-stems/src/StemSeven/RimVanishing.agda) illustrates the placement of private lemmas in dependency order. A module remains separate where it has other clients or is a prerequisite of another build stage.
* [The algebra of π₉(S³)](stable-stems/src/UnstableNineAlgebra.agda) puts the quotient, the size estimate and the generator in a single proof of `solve`. The [geometric argument](stable-stems/src/UnstableNineBoundary.agda) stays separate.

The [migration map](stable-stems/consolidation.json) records the destination of each stem module retired in the first consolidation. A destination gives the location of the argument. Its local names need not be public. External code that imported an internal lemma directly may need to use the destination's public theorem instead.

## Other developments

* In BS³ each [north](bs3/agda/project/SyntheticGeometry/BS3/Selected/CarrierNorthScalarTargetBeta.agda) and [south](bs3/agda/project/SyntheticGeometry/BS3/Selected/CarrierSouthScalarTargetBeta.agda) target now contains the common edge proof. The constructor cases retain their concrete endpoint comparisons. Import the corresponding target for `top`, `bottom`, `incoming` and `outgoing`.
* In the uniform grid, unit sections at two and four and the real wall calculation are now internal to the endpoints. The comparison modules `Hopf.Comparisons.Real` and `Hopf.Comparisons.Complex` have moved into [RealFamily](grid/cubical-comparisons/supplement/src/Hopf/Comparisons/RealFamily.agda) and [ComplexFamily](grid/cubical-comparisons/supplement/src/Hopf/Comparisons/ComplexFamily.agda). Some large parameterized aliases including `T`, `Read`, `Axes`, `Raw`, `R` and `G` now expose fewer fields. For other fields, instantiate the underlying generic module directly.
* The [shared grid](grid/shared/README.md) includes the six source changes of the December 10 uniform review, covering a retained carrier calculation and bounded cochain sections. In Hopf invariant one, [the page sizes](grid/hopf-invariant-one/project/HopfInvariantOne/Geometry/ColoredJoinPageSizes.agda) and [the interior estimate](grid/hopf-invariant-one/project/HopfInvariantOne/Geometry/AdmissibleJoinInteriorProduct.agda) stay in separate files. The first retains the proof for arbitrary finiteness witnesses. The second applies the normalized comparison in the same context as the row product estimate.

For the other public branches see [the scope-specific build guide](OPTIMIZATION.md). Its default probes have time and memory limits. Full branch checks can require considerably larger limits. The [comparison checker](OPTIMIZATION.md#grid-comparison-supplement) finds all its pinned Cubical inputs in a complete checkout. The stem package includes the dependencies of its clients. Check the uniform grid, comparison, BS³ and Hopf-invariant-one clients separately when changing shared proofs.

## Seventh stem module names

For imports under `StemSeven`, the following names replace the numbered checkpoints in earlier manifests. The module `Calculation₂₀` in the last row is now `FromProjection`. The [notation guide](NOTATION.md) describes the other proof families.

| Earlier name | Current name |
|---|---|
| `CheckpointThree` | [JamesReductionImports](stable-stems/src/StemSeven/JamesReductionImports.agda) |
| `CheckpointFive` | [TwoPrimaryCriterion](stable-stems/src/StemSeven/TwoPrimaryCriterion.agda) |
| `CheckpointSix` | [BoundsFromThreeSphere](stable-stems/src/StemSeven/BoundsFromThreeSphere.agda) |
| `CheckpointSeven` | [SixfoldSuspension](stable-stems/src/StemSeven/SixfoldSuspension.agda) |
| `CheckpointEight` | [OddTorsionBounds](stable-stems/src/StemSeven/OddTorsionBounds.agda) |
| `CheckpointNine` | [FivePrimaryDecomposition](stable-stems/src/StemSeven/FivePrimaryDecomposition.agda) |
| `CheckpointTwenty` | [PrimaryAssembly](stable-stems/src/StemSeven/PrimaryAssembly.agda) |

## Degrees eight and nine

The [additional stem package](stable-stems/through-nine/README.md) has one import root. The [migration table](stable-stems/through-nine/README.md#moving-from-the-earlier-ninth-stem-package) maps earlier helper modules into the current proof files. The [unstable table](stable-stems/through-nine/UNSTABLE.md) includes the two additional columns.

## Degrees ten and eleven

The [entry point](stable-stems/through-eleven/src/HigherStems.agda) separates the stable charts, unstable charts and spectrum. Private lemmas used by a single proof live in named submodules of that proof. Shared arguments such as [Toda reversal](stable-stems/through-eleven/src/TodaReversal.agda) and the [splitting by an even Hopf invariant](stable-stems/through-eleven/src/EvenHopfSplitting.agda) remain independently importable. The [proof guide](stable-stems/through-eleven/PROOFS.md) links to the files containing the constructions.
