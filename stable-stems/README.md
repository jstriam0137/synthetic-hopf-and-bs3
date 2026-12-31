# Stable and unstable homotopy groups of spheres

[Degrees 0–7](client/StableStemsThroughSeven.agda) · [Degrees 8–9](through-nine/README.md) · [Degrees 10–11](through-eleven/README.md) · [Unstable groups 0–9](through-nine/UNSTABLE.md) · [Unstable groups 10–11](through-eleven/UNSTABLE.md) · [Degrees 12–13](through-thirteen/README.md) · [Unstable groups 12–13](through-thirteen/UNSTABLE.md) · [Degrees 14–20](through-twenty/README.md) · [Unstable groups 14–20](through-twenty/UNSTABLE.md) · [Spectrum through eleven](through-eleven/src/SphereThroughEleven.agda) · [Base layout](docs/dependencies.md)

This development in safe Cubical Agda computes πₙ₊ₛ(Sⁿ) for n ≥ 1 and 0 ≤ s ≤ 20, and also π₂₃(S²). Earlier extension guides record the original stages of the proofs. The [summary](../Summary.agda) gives explicit equivalences throughout this range. The stable range starts at n = s + 2. In the statements below k counts further suspensions. Cubical's `π'Gr j` uses maps from Sʲ⁺¹.

| s | Stable group | Coordinate | Declarations |
|---|---|---|---|
| 0 | ℤ | Degree | `zeroth` |
| 1 | ℤ/2 | η | `first`, `first-at-one` |
| 2 | ℤ/2 | η² | `second-stem`, `second-stem-at-one` |
| 3 | ℤ/24 | ν | `third-stem`, `third-stem-at-one` |
| 4 | 0 | | `fourth-stem` |
| 5 | 0 | | `fifth-stem` |
| 6 | ℤ/2 | ν² | `sixth-stem`, `sixth-stem-at-one` |
| 7 | ℤ/240 | σ | `seventh-stem`, `seventh-stem-at-one` |
| 8 | (ℤ/2)² | ν̄, ση | [`eighth-stem`](through-nine/src/EighthClassification.agda) |
| 9 | (ℤ/2)³ | ν³, ση², μ | [`ninth-stem`, `classified`](through-nine/src/NineClassification.agda) |
| 10 | ℤ/6 | μη + β₁ | [`stable`](through-eleven/src/TenthComplete.agda) |
| 11 | ℤ/504 | d + E⁸x(w) + t | [`Stable.marked`, `Stable.cyclic`](through-eleven/src/ElevenComplete.agda) |
| 12 | 0 | | [stable vanishing](through-thirteen/src/StemComplete.agda) |
| 13 | ℤ/3 | α₁β₁ | [`stable`, `spectrum`](through-thirteen/src/ThirteenComplete.agda) |
| 14 | (ℤ/2)² | σ², κ | [FourteenSelected](through-twenty/src/FourteenSelected.agda) |
| 15 | ℤ/480 × ℤ/2 | ρ₂, ηκ and the odd generators | [FifteenComplete](through-twenty/src/FifteenComplete.agda) |
| 16 | (ℤ/2)² | η\* and the filtration-seven class | [SixteenMarked](through-twenty/src/SixteenMarked.agda) |
| 17 | (ℤ/2)⁴ | η\*η, κν and the filtration-eight and filtration-nine classes | [SeventeenMarked](through-twenty/src/SeventeenMarked.agda) |
| 18 | ℤ/8 × ℤ/2 | ν\*, μη | [EighteenIntegral](through-twenty/src/EighteenIntegral.agda) |
| 19 | ℤ/264 × ℤ/2 | ξ, σ̄ and generators at 11 and 3 | [NineteenIntegral](through-twenty/src/NineteenIntegral.agda) |
| 20 | ℤ/24 | g with 12g = κν² | [TwentyExplicit](through-twenty/src/TwentyExplicit.agda) |

The [simultaneous choice](through-thirteen/src/RimProjection.agda) supplies explicit equivalences in stems 9 and 11. The following descriptions explain how the original markings work. The [guide to the twentieth stem](through-twenty/TWENTY.md) explains how the 2-primary generator is chosen.

The ninth stem uses any low Moore representative μ₃ to specify μ. The theorem `classified` gives the existence of an isomorphism under propositional truncation. The [Toda membership criterion](through-nine/src/MooreToda.agda) makes no such choice. See the [proof guide and Agda example](through-nine/README.md) for the comparison with multiplication by η.

In degree ten the marked equivalence is independent of the Moore representative. In degree eleven `marked` accepts a member d of ⟨225σ, 16, 9ν⟩ and a corrected lift w. The class t is the projective obstruction at seven. The theorem `cyclic` gives the truncated equivalence. See the [generator coordinates](through-eleven/README.md#the-generators) and [proofs](through-eleven/PROOFS.md).

## The marked generators

The third stem uses the [specified quaternionic projection](src/CayleyDicksonPointedProjection.agda). Its square is the generator in the [sixth stem](client/MarkedSixth.agda). The [detector](src/NuSquareDetection.agda) uses Sq⁴Sq⁴ and the Adem relation on a cofiber with cells in dimensions 8, 12 and 16.

Write h for the [BS³-induced octonionic projection](src/BS3OctonionicProjection.agda) S¹⁵ → S⁸. The [seventh-stem chart](client/MarkedSeventh.agda) sends 1 to σ = stabilize h. The tests [at 3](src/BS3AtThree.agda) and [at 5](src/BS3AtFive.agda) establish 80σ ≠ 0 and 48σ ≠ 0. Together with the two-primary calculation these prove that σ has order 240. The marking begins at Eh in π₁₆(S⁹) and persists through suspension. The [cofiber criterion](src/ProjectionConsequences.agda) characterizes the exponents for which a power of the unit extends over the cofiber. The earlier chart sending 1 to 225σ + ρ + z is retained in [SeventhStemClient](client/SeventhStemClient.agda) and the unstable client. See the [notation guide](../NOTATION.md) for the distinction.

For degrees zero through seven the [unstable client](client/UnstableClient.agda) gives the low-dimensional exceptions, vanishing in positive degrees below the diagonal, and selected suspension maps. For example, each map ℤ/30 → ℤ/60 → ℤ/120 in π₁₂(S⁵) → π₁₃(S⁶) → π₁₄(S⁷) sends 1 to 2.

The [unstable calculations in degrees eight and nine](through-nine/UNSTABLE.md) start with the low groups and follow their generators under suspension. For the last two suspension maps in the ninth stem, see [NineClassification.Coordinates](through-nine/src/NineClassification.agda).

## Reproduce the stem calculation

Use Linux or WSL with the [pinned Agda runtime](../TOOLCHAINS.md#cubical-agda) and a native Linux output directory. Set `AGDA_RUNTIME` to the directory containing `agda` and `data/`. From the repository root, choose unused output paths and run

```sh
python3 -B stable-stems/tools/pack.py "$HOME/stable-stems-source.zip"
python3 -B stable-stems/tools/fast.py "$HOME/stable-stems-source.zip" \
  --runtime "$AGDA_RUNTIME" --output "$HOME/stable-stems-build"
```

These commands cover the base through degree seven. The first command verifies the selected files and recreates the source-only package. The second runs a cold build with up to seven concurrent Agda processes, each using one runtime capability. It checks every source and the actual dependency graph of the combined client. See [parallel settings and reproducibility](docs/dependencies.md) and [foundations](FOUNDATIONS.md). The build directory receives the log files, dependency graphs, audit and run status.

The [recorded cold build](docs/cold-summary.json) checked all 3,074 modules from zero initial interfaces in 858.35 seconds. Peak sampled process-tree RSS was 13.20 GiB. The foundations audit passed. See the [shared proofs](../SHARED-PROOFS.md) and [marked low stems in Rocq](../bs3/supplements/rocq-stems/README.md).

Use the same archive and build directory to check the eighth and ninth stems. The [extension](through-nine/src/NinthStemPackage.agda) imports the base. Its checker stages a private copy and rechecks every additional proof.

~~~sh
python3 -B stable-stems/through-nine/replay.py --runtime "$AGDA_RUNTIME" \
  --package "$HOME/stable-stems-source.zip" --base "$HOME/stable-stems-build" \
  --profile large-block --output "$HOME/stems-nine-build"
~~~

The [extension check](through-nine/receipt.json) rebuilt 269 modules in 232.62 s over the cached base. See [measurements and scope](through-nine/PERFORMANCE.md). The [Taylor proof](../taylor/README.md) has its own build. Keep their import roots separate because the two developments use different modules named `SquareOrder`.

To check degrees ten and eleven, pass the verified output of the preceding command as the new base.

~~~sh
python3 -B stable-stems/through-eleven/replay.py --runtime "$AGDA_RUNTIME" \
  --package "$HOME/stable-stems-source.zip" --base "$HOME/stems-nine-build" \
  --output "$HOME/stems-eleven-build"
~~~

The [combined client](through-eleven/src/HigherStems.agda) includes both diagonals. The [receipt](through-eleven/receipt.json) and [performance report](through-eleven/PERFORMANCE.md) cover the extension over the cached through-nine build.

Use the through-eleven output for stems twelve and thirteen and the initial bounds in degree fourteen. The extension through twenty uses the full build.

~~~sh
python3 -B stable-stems/through-thirteen/replay.py --runtime "$AGDA_RUNTIME" \
  --base "$HOME/stems-eleven-build" --output "$HOME/stems-thirteen-build" --full
~~~

For stems fourteen through twenty, the [combined check](../SUMMARY.md#reproduce-the-check) uses these outputs and the Taylor build. It also checks the summary and the computational table.

[Notices](NOTICE.md) · [License](LICENSE) · [Module provenance](provenance.json) · [Changes from the marked package](integration.json)

## Check a local edit

For changes in `through-eleven/src` see the [degree 10–11 replay](through-eleven/README.md#replay). For changes in `through-nine/src`, follow the [extension recheck instructions](through-nine/README.md#recheck-a-local-edit). The commands below concern the pinned base.

After a verified cold build, edit an existing proof in this repository. Run the following from the repository root with a fresh output directory on Linux or WSL.

```sh
python3 -B stable-stems/tools/recheck.py --base "$HOME/stable-stems-build" \
  --runtime "$AGDA_RUNTIME" --output "$HOME/stems-edit-1"
```

By default the [incremental checker](tools/recheck.py) finds changed sources and the stem clients that depend on them. To check a narrower selection, append one or more module names such as `MarkedSeventh`. The output receipt lists any affected clients or edited modules outside that selection. See [the scope of incremental checks](docs/dependencies.md).

## Base entry points

* [LowerStemClient](client/LowerStemClient.agda)
* [QuaternionicCellClient](client/QuaternionicCellClient.agda)
* [LowRangeClient](client/LowRangeClient.agda)
* [SelfJoinClient](client/SelfJoinClient.agda)
* [CayleyDicksonNuSquare](client/CayleyDicksonNuSquare.agda)
* [IntegralStemClient](client/IntegralStemClient.agda)
* [SeventhStemClient](client/SeventhStemClient.agda)
* [VanishingClient](client/VanishingClient.agda)
* [GeometryReplay](client/GeometryReplay.agda)
* [OctonionicTestClient](client/OctonionicTestClient.agda)
* [SixthClient](client/SixthClient.agda)
* [MarkedSixth](client/MarkedSixth.agda)
* [OddOctonionClient](client/OddOctonionClient.agda)
* [ProjectiveAttachingPath](client/ProjectiveAttachingPath.agda)
* [OddGeometryClient](client/OddGeometryClient.agda)
* [MarkedSeventh](client/MarkedSeventh.agda)
* [StableStemsThroughSeven](client/StableStemsThroughSeven.agda)
* [UnstableClient](client/UnstableClient.agda)
* [LineFive](client/LineFive.agda)
