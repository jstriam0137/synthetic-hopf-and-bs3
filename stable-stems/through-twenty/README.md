# Homotopy groups of spheres in stems 14–20

[Group table](UNSTABLE.md) · [Statements](../../Summary.agda) · [Computable table](statements/SphereClassification.agda) · [Verification](../../Verification.agda) · [Replay](../../SUMMARY.md#reproduce-the-check)

The calculation gives πₙ₊ₛ(Sⁿ) for every n ≥ 1 and 14 ≤ s ≤ 20. The stable range starts at n = s + 2. In each stable theorem, k counts suspensions beyond that point. The spectrum theorem gives the same group in each Postnikov section that retains it.

| s | Stable group | Sphere theorem | Spectrum theorem |
|---|---|---|---|
| 14 | (ℤ/2)² | [FourteenSelected.fourteenth-stem](src/FourteenSelected.agda) | `spectrum` |
| 15 | ℤ/480 × ℤ/2 | [FifteenComplete.fifteenth-stem](src/FifteenComplete.agda) | `spectrum` |
| 16 | (ℤ/2)² | [SixteenMarked.stable](src/SixteenMarked.agda) | `spectrum` |
| 17 | (ℤ/2)⁴ | [SeventeenMarked.stable](src/SeventeenMarked.agda) | `spectrum` |
| 18 | ℤ/8 × ℤ/2 | [EighteenIntegral.eighteenth-stem](src/EighteenIntegral.agda) | `section` |
| 19 | ℤ/264 × ℤ/2 | [NineteenIntegral.nineteenth-stem](src/NineteenIntegral.agda) | `section` |
| 20 | ℤ/24 | [TwentyExplicit.twentieth-stem](src/TwentyExplicit.agda) | `section` |

The table displays invariant factors. The proofs often keep primary components separate. In particular 480 = 32·3·5 and 264 = 8·11·3. All seven stable equivalences and all entries of the unstable table are explicit.

## Generators and products

* **14 and 15.** The Hopf invariant of κ₇ resolves the remaining choice of basis in stem 14, with axes σ² and κ. In stem 15 the binary axes are ρ₂ and ηκ. Two classes from S³ supply the odd components. See the [invariant factors](statements/VerifyInvariantFactors.agda) and the [product with η](src/RhoEtaSection.agda).
* **16 and 17.** The two classes in stem 16 are η\* and the unique nonzero class of filtration seven. The next basis consists of η\*η, κν and the filtration-eight and filtration-nine classes. The [marked products](src/SeventeenMarkedProducts.agda) and [section coordinates](src/SeventeenSectionCoordinates.agda) record the comparison.
* **18.** The bracket ⟨σ, 2σ, ν⟩ has [a unique value](src/NuStarUnique.agda), ν\*. Together with μη it gives the two coordinates. The [nonvanishing test](src/EtaStarSecondProduct.agda) and [kernel calculation](src/EighteenEtaKernel.agda) identify η\*η² with 4ν\* in the binary subgroup.
* **19.** The [binary axes](src/NineteenMarked.agda) ξ and σ̄ come from ⟨4ρ₂, 8, 3ν⟩ and ⟨σ², η, ν⟩. The first 11-primary class and a suspended cubic James class complete the chart. [Right multiplication by η](src/NineteenEtaCoordinates.agda) carries (a,b) in ℤ/8 × ℤ/2 to 4bξ. On S⁶ the [order-32 class](src/NineteenSixthBinary.agda) doubles to W₆σ² and suspends to σ̄. The other binary generator has order eight and suspends to ξ. See also the [suspensions from S⁷ through S¹⁰](src/NineteenMiddleSuspensions.agda).
* **20.** The [2-primary subgroup](src/TwentyBinaryChart.agda) is cyclic of order eight, with involution κν². The [3-primary chart](src/TwentyOddChart.agda) has a specified generator. The [integral construction](src/TwentyAssembly.agda) combines these coordinates by the Chinese remainder theorem.

## Choosing a generator in stem 20

The [fourfold bracket](src/TwentyConeOrbit.agda) gives exactly the four solutions of 4x = κν². Fixing both coextension tracks still leaves all four values. An explicit [chart for the subgroup of doubles](src/TwentyDoublesCoordinates.agda) identifies it with ℤ/12. Its binary generator h is a specified half of κν². Requiring 2x = h leaves two possible binary generators x, differing by κν². The [comparison of lifts](TWENTY.md) selects one of them. With u the stabilized 3-primary generator, the resulting integral generator g satisfies 9g = x, 12g = κν² and 16g = u.

The [chart on S⁶](src/TwentySixthMarked.agda) specifies a generator of order four which doubles to ν₆κ₉ν₂₃ and stabilizes to h. The [two suspension matrices](src/TwentySixthMatrix.agda) send ((a,b,c),t) to ((16b,2c),0,t,0) from S⁵ to S⁶, then ((a,b),c,d,e) to (b,d) from S⁶ to S⁷. The [unstable table](UNSTABLE.md) combines coprime cyclic factors.

[The selected generator](src/TwentyExplicit.agda) supplies all charts from S⁷ on, including those for the truncated sphere spectrum. The [Hopf image on S⁷](src/TwentySeventhAxis.agda) stabilizes to κ independently of that choice. There are actual splittings of [π₃₀(S¹⁰)](src/TwentyTenthIntegral.agda) as π₂₀ˢ × ℤ/504 and [π₃₈(S¹⁸)](src/TwentyRimIntegral.agda) as ℤ/12 × π₂₀ˢ. The [middle lift](src/TwentyMiddleLift.agda) shows that every desuspension of W₂₁ has order two.

## Reusable results

For an odd prime p the [first occurrence theorem](src/FirstOccurrence.agda) identifies the first positive stem with p-torsion on odd spheres of dimension at least three. In stem 2p−3 the entire p-primary subgroup is cyclic of order p. The [Bockstein normalization](src/FirstOccurrenceMarked.agda) selects the class on S³. See [even spheres](src/EvenFirstOccurrence.agda), [the shift on S²](src/FirstOccurrenceTwo.agda), [explicit prime instances through 13](src/FirstPrimeCharts.agda) and [the following gap](src/FirstPrimeGap.agda).

The [James splitting at odd moduli](src/OddJamesPrimary.agda) applies both to full primary subgroups and to the subgroups killed by a fixed power. The [Moore test](src/WhiteheadMoore.agda) and its [application to W₁₉](src/TwentyWhiteheadMoore.agda) control desuspension in stem 20.

These lemmas also apply to other stems.

* [`ConnectedChoice.Descent`](src/ConnectedChoice.agda) extracts the common value of a map from a merely inhabited, path-connected type to a set. Its `computes` lemma identifies the result at each input.
* [`PointwiseAdemNormalForm.adem`](src/PointwiseAdemNormalForm.agda) simplifies an Adem relation at the level of operations. It omits even coefficients and removes Sq⁰ before passing to cohomology.
* [`FourSwaps.Compare`](src/FourSwaps.agda) transports a norm equation along a homotopy between loop-coordinate permutations. The square in `Block` lets us remove four transpositions at a time.
* [`SmashCell.straighten`](src/SmashCell.agda) contracts an exceptional track on a face of a cube while keeping the endpoints and the complementary prescribed faces fixed. The same proof works in dimensions 10, 17 and 18.
* [`ThreeFactorMirror.Adjacent.joined`](src/ThreeFactorMirror.agda) compares the two orders of a threefold join using nullhomotopies of the adjacent pairs. The centres of those nullhomotopies can be arbitrary.
* [`CyclicKernelMultiple.Image.generate`](src/CyclicKernelMultiple.agda) proves that H(w) generates the image of H if w generates the kernel of E and every inhabited fibre of H meets that kernel. Four Whitehead square calculations use it.
* [`BinarySubspace`](src/BinarySubspace.agda) gives kernels, equalizers and fixed points of additive maps a common interface for computations in mod-2 cohomology.
* [`TowerPrimary.count-at`](src/TowerPrimary.agda) bounds the image of a separated homomorphism when the group at the endpoint admits halving. The [terminal segments](src/StableTimeline.agda) of the sphere tower share that endpoint. See the [calculations in stem 16](src/SixteenEstimate.agda).
* [`PowerTorsion.reduced-power`](src/PowerTorsion.agda) turns a uniform exponent for elements of p-power order into the cancellation law used in the primary decompositions. See [stem 19](src/NineteenLowIntegral.agda) and [stem 20](src/TwentyLowFactors.agda).
* [`SphericalBoundary.At.on-kernel`](src/SphericalBoundary.agda) shows that a transgressed class vanishes on the kernel of projection whenever its transgression vanishes on spheres. [`TowerDoubleLift.Coordinate`](src/TowerDoubleLift.agda) packages the two calculations of a coordinate and its double. [FourteenDoubles](src/FourteenDoubles.agda) contains examples of both lemmas.
* [`CoprimeCyclic.At.at-multiple`](src/CoprimeCyclic.agda) gives the two coordinates of any natural multiple of 1 in the chosen Chinese remainder equivalence.

## Replay

Follow the [combined check](../../SUMMARY.md#reproduce-the-check). The [manifest](sources.json) records the selected sources. Its two paths `statements/Summary.agda` and `statements/Verification.agda` refer to the files at the repository root, copied into the build at replay time. The [driver](replay.py) stages 617 of the 621 files in the [preceding extension](../through-thirteen/README.md). Two replacements subsume the earlier four modules `KappaSeparation`, `SigmaIndivisible`, `SqEightAdem` and `SqEightFactor`. The previous release remains independently reproducible.

The [batch order](batches.txt) shares dependency loading within each process. The [entry points](entrypoints.txt) include the independent product, suspension and prime comparisons as well as the main verification. See [what is measured](METRICS.md) and the [license](LICENSE).
