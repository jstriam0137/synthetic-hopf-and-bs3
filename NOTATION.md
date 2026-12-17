# Notation and proof guide

Start with [the statements through degree seven](stable-stems/client/StableStemsThroughSeven.agda) and the tables [through degree nine](stable-stems/through-nine/UNSTABLE.md) and [for degrees ten and eleven](stable-stems/through-eleven/UNSTABLE.md). For the first two stems, compare [the Rocq statements](bs3/supplements/rocq-stems/LowStems.v). Each development fixes its own sphere coordinates.

## Degrees and generators

In πₘ(Sⁿ), the stem is s = m − n. The stable families take n = s + 2 + k, where k counts further suspensions. For instance, the second stem at k = 0 is π₆(S⁴). In [Agda's range module](stable-stems/src/StableStems/Range.agda), `dimension k` is n and `index k` is m − 1.

| Mathematics | Cubical Agda | Rocq |
|---|---|---|
| Pointed sphere Sⁿ | `S₊∙ n` | `psphere n` |
| πₘ(Sⁿ) as a group, m = j + 1 | `π'Gr j (S₊∙ n)` | `Pi m (psphere n)` |
| Group isomorphism | `GroupEquiv` | `GroupIsomorphism` |
| ℤ/2 and its generator | `ℤGroup/ 2` and `(1 , tt)` | `cyclic_two` and `true` |
| First stem and image of 1 | `first`, `first-at-one` | `first_stem`, `first_stem_one` |
| Second stem and image of 1 | `second-stem`, `second-stem-at-one` | `second_stem`, `second_stem_one` |

Agda's `π' m` takes the homotopy degree directly. `∣ f ∣₂` is the class of a pointed map, and `1π' m` is the neutral class. In Rocq the neutral element of `cyclic_two` is `false`. In [UnstableClient](stable-stems/client/UnstableClient.agda), `four-two` and `five-three` refer to π₄(S²) and π₅(S³). Their Rocq counterparts are `pi4_s2` and `pi5_s3`.

Write E for suspension. Starting with the complex Hopf map η₂ ∶ S³ → S², set ηₙ₊₁ = Eηₙ. The product η² is ηₙ ∘ ηₙ₊₁ in the indicated dimension. In Rocq, `stable_eta k` denotes ηₖ₊₃. The second-stem generator `stable_eta_square k` is this product with n = k + 4.

### Which class does the isomorphism mark?

* [Third](stable-stems/src/StableStems/Third.agda) sends 1 to ν, represented initially by the suspension of the [quaternionic projection](stable-stems/src/CayleyDicksonPointedProjection.agda). [MarkedSixth](stable-stems/client/MarkedSixth.agda) sends 1 to ν², starting at π₁₄(S⁸).
* [MarkedSeventh](stable-stems/client/MarkedSeventh.agda) sends 1 to σ, the stabilization of the [BS³ projection](stable-stems/src/BS3OctonionicProjection.agda) h ∶ S¹⁵ → S⁸. Use `seventh` and `image-of-one` for the spectrum group, or `seventh-stem k` and `seventh-stem-at-one k` for spheres, starting with Eh. The stable statements above reexport these names.
* [SeventhStemClient](stable-stems/client/SeventhStemClient.agda) uses the earlier generator 225σ + ρ + z, with ρ and z the classes at 3 and 5. Its `seventh-range` and `UnstableClient.seventh-stem` use [the earlier sphere isomorphism](stable-stems/src/StableStems/SeventhRange.agda). Qualify the module when referring to the image of 1.

In [Projection](stable-stems/src/StemSeven/Projection.agda), `A`, `G` and `D₇` are π₁₅(S⁸), π₁₆(S⁹) and π₁₄(S⁷). The [comparison](stable-stems/src/StemSeven/Stable.agda) `bridge` identifies `G` with the spectrum group `K`. In [JamesFibre](stable-stems/src/StemSeven/JamesFibre.agda), `q` of type `Map` is a pointed map S⁷ → S⁴ and `Chart q` asserts a mere pointed equivalence of its fibre with S³.

### Toda brackets and primary coordinates

In [stem eight](stable-stems/through-nine/src/EighthClassification.agda), ν̄ denotes the single element of ⟨ν, η, ν⟩ and ση denotes composition with η on the right. The coordinates on the first stable sphere S¹⁰ are ordered (ν̄, ση). The [product calculation](stable-stems/through-nine/src/NineProducts.agda) gives ε = ν̄ + ση and identifies ν̄η with ν³.

In [stem nine](stable-stems/through-nine/src/NineClassification.agda), μ denotes E⁸μ₃ for a low Moore representative μ₃. The ordered basis on S¹¹ is (ν³, ση², μ). Write σ₂ = 225σ for the 2-primary component of σ in ℤ/240. Then 8σ₂ = 120σ. The [bracket](stable-stems/through-nine/src/MooreToda.agda) ⟨η, 2, 8σ₂⟩ is the coset of μ modulo the span of ν³ and ση². The theorem `indecomposables` characterizes the same coset without choosing μ₃.

In [stem ten](stable-stems/through-eleven/src/TenthComplete.agda), β₁ is the unique value of ⟨16ν, 16ν, 16ν⟩. The coordinate of μη is 3 and that of β₁ is 4 modulo 6. In the [spectrum](stable-stems/through-eleven/src/SphereThroughEleven.agda), right multiplication by η sends (i,j,k) in the ninth-stem basis to 3k modulo 6.

In [stem eleven](stable-stems/through-eleven/src/ElevenCoordinates.agda), d ∈ ⟨225σ, 16, 9ν⟩, x(w) ∈ π₁₆(S⁵) has order nine, and t has order seven. The images of 441, 280 and 288 modulo 504 are d, E⁸x(w) and t respectively. Their sum is the image of 1. The equality 4d = μη² holds for every d.

## Reading the 41 Run modules

These are proof modules in `StemSeven`. The tables group them by mathematical question. To follow the lower-dimensional argument, start with [FifthStem](stable-stems/src/StemSeven/FifthStem.agda). Read its `eight`, `fifth-stem`, `lower-nine` and `postcompose` in order. For the recognition of Hopf projections, skip to the last table.

[ProjectiveExtension](stable-stems/src/StemSeven/ProjectiveExtension.agda) names ΩS³ `L`. [MooreJamesCell](stable-stems/src/StemSeven/MooreJamesCell.agda) names the total space of the circle bundle over L `R`. The [cell filtration](stable-stems/src/StemSeven/EnhancedChain.agda) uses Xᵢ for its i-skeleton. J₂ denotes the second James stage. [NoOneSix.excludes](stable-stems/src/StemSeven/NoOneSix.agda) says that no pointed map S¹¹ → S⁶ has Hopf invariant one.

### James–Hopf maps and the suspension kernel

[TwoRims](stable-stems/src/StemSeven/TwoRims.agda) supplies the nonvanishing tests `four` and `five`. The two tests concern the [Whitehead composites](stable-stems/src/StemSeven/SquareTests.agda) used at S⁴ and S⁵.

| Module | Role in the proof |
|---|---|
| [RimRunJames](stable-stems/src/StemSeven/RimRunJames.agda) | Extend the ordered-pair rule to the James–Hopf map ΩS³ → ΩS⁵. |
| [RimRunSquare](stable-stems/src/StemSeven/RimRunSquare.agda) | Show that a class in the kernel of E on π₉(S⁴) is zero or [ι₄, ι₄] ∘ η². |
| [RimRunQuaternion](stable-stems/src/StemSeven/RimRunQuaternion.agda) | Prove injectivity on the quaternionic summand of π₉(S⁴). |
| [RimRunDetect](stable-stems/src/StemSeven/RimRunDetect.agda) | Compute the James–Hopf image of the lifted product as η₅η₆η₇. |
| [RimRunFive](stable-stems/src/StemSeven/RimRunFive.agda) | Deduce the S⁵ test from the S⁴ test and the boundary comparison. |
| [RimRunZero](stable-stems/src/StemSeven/RimRunZero.agda) | Show that the collapse of a class in π₇(J₂(S²)) has Hopf invariant zero. |

### Factorization in π₈(S³)

The goal [LowerLift.Eight](stable-stems/src/StemSeven/LowerLift.agda) says every class factors through S⁷. The shared excision and lifting lemmas occur first.

| Module | Role in the proof |
|---|---|
| [NineRunExcision](stable-stems/src/StemSeven/NineRunExcision.agda) | Lift a sphere map through an inclusion when its quotient is null in the excision range. |
| [NineRunMoore](stable-stems/src/StemSeven/NineRunMoore.agda) | Compute vanishing in degrees 6 and 7 and an exponent of 3 in degree 8 for the degree-three Moore space. |
| [NineRunLift](stable-stems/src/StemSeven/NineRunLift.agda) | Represent π₉(S³) on X₇ and set up the lower skeleta. |
| [EightRunLift](stable-stems/src/StemSeven/EightRunLift.agda) | Use the Moore quotient X₆/X₄ to factor maps S⁷ → X₆ through X₅. |
| [EightRun](stable-stems/src/StemSeven/EightRun.agda) | Show that composites through S⁴, S⁵, S⁶ or S⁷ have a common right factor η₇. |
| [EightRunControl](stable-stems/src/StemSeven/EightRunControl.agda) | Control maps into ΩS³ on seven-spheres by restriction to the S² × S³ chart. |
| [EightRunRetract](stable-stems/src/StemSeven/EightRunRetract.agda) | Retract the fibre of the second James collapse onto its S² axis. |
| [EightRunDetector](stable-stems/src/StemSeven/EightRunDetector.agda) | Construct the smash product coordinate with values in ΩS⁶. |
| [EightRunProjection](stable-stems/src/StemSeven/EightRunProjection.agda) | Prove that twice the projection to π₇(S⁴) vanishes. |
| [EightRunCube](stable-stems/src/StemSeven/EightRunCube.agda) | Use η³ ≠ 0 to reduce this projection to zero or η₄η₅η₆. |
| [EightRunResult](stable-stems/src/StemSeven/EightRunResult.agda) | Combine the fibre calculation with the local X₇ to X₆ lifting condition. |

### Postcomposition in degree nine

[WeakSix.Nine](stable-stems/src/StemSeven/WeakSix.agda) says p ∘ E⁵x = 0 for x in π₉(S³) and every pointed p ∶ S⁸ → S⁷. The separate `LowerLift.Nine` condition E²x = 0 would imply this statement.

| Module | Role in the proof |
|---|---|
| [NineRunRead](stable-stems/src/StemSeven/NineRunRead.agda) | Express the test on ΩS³ and eliminate contributions of exponent 3. |
| [NineRunBottom](stable-stems/src/StemSeven/NineRunBottom.agda) | Bound π₁₃(Σ⁵X₆) by exponent 3 using the fourth and fifth stems. |
| [NineRunSplit](stable-stems/src/StemSeven/NineRunSplit.agda) | Split off a top cell after suspension when its attaching map becomes null. |
| [NineRunResult](stable-stems/src/StemSeven/NineRunResult.agda) | Reduce postcomposition to the last attaching map when η₇ lifts. |
| [NineRunEta](stable-stems/src/StemSeven/NineRunEta.agda) | Use a lift of η₇ to reduce the attaching class to the bottom sphere. |
| [NineRunCell](stable-stems/src/StemSeven/NineRunCell.agda) | Identify the quadratic class on X₄ with the collapse class. |
| [NineRunClass](stable-stems/src/StemSeven/NineRunClass.agda) | Keep the sign in the linear coordinate on ΩS⁵. Here σ is the suspension unit S⁴ → ΩS⁵. |
| [NineRunTwo](stable-stems/src/StemSeven/NineRunTwo.agda) | Use incidence ±2 to kill doubles and extend mod-two classes. |
| [NineRunParity](stable-stems/src/StemSeven/NineRunParity.agda) | Use triples in the third stem to control homomorphisms into groups of exponent 2. |
| [NineRunShort](stable-stems/src/StemSeven/NineRunShort.agda) | Prove the local splitting and deduce the postcomposition test without assuming η³ ≠ 0. |

### Integral and mod-two calculations on the skeleta

The integral calculation feeds into [RimVanishing](stable-stems/src/StemSeven/RimVanishing.agda). The mod-two tests are used by [ExcludeTwo](stable-stems/src/StemSeven/ExcludeTwo.agda).

| Module | Role in the proof |
|---|---|
| [RimRunClasses](stable-stems/src/StemSeven/RimRunClasses.agda) | Normalize the James–Hopf pullbacks and prove D₂ ⌣ D₂ = 2b. |
| [RimRunGenerator](stable-stems/src/StemSeven/RimRunGenerator.agda) | Show that the pullback of b generates H⁸(R, ℤ). |
| [RimRunFactor](stable-stems/src/StemSeven/RimRunFactor.agda) | Use degree-eight cohomology to detect maps to S⁸ from spaces of dimension at most eight. |
| [RimRunBottom](stable-stems/src/StemSeven/RimRunBottom.agda) | Show that 3 kills the image on π₁₄ of every pointed map Σ⁵X₆ → S⁷ under the lower-stem hypotheses. |
| [RimRunReduce](stable-stems/src/StemSeven/RimRunReduce.agda) | Use the suspended splitting to reduce to the six-skeleton. |
| [RimRunMod](stable-stems/src/StemSeven/RimRunMod.agda) | Restrict mod-two cohomology to the relevant skeleton and attaching sphere. |
| [RimRunCoefficients](stable-stems/src/StemSeven/RimRunCoefficients.agda) | Show that adjoining an eight-cell preserves the two coefficient tests. |

### Recognizing S¹⁵ → S⁸ by its Hopf invariant

Here `SphereFibre f` asserts a mere equivalence of the basepoint fibre with S⁷. The [recognition theorem](stable-stems/src/StemSeven/SeventhStem.agda) uses a projection with this property as input.

| Module | Role in the proof |
|---|---|
| [FamilyRunCore](stable-stems/src/StemSeven/FamilyRunCore.agda) | Construct the Hopf map from a product on S⁷ and an identification S¹⁵ ≃ S⁷ ∗ S⁷. |
| [FamilyRunPushout](stable-stems/src/StemSeven/FamilyRunPushout.agda) | Compare the join map with the bundle clutched by left division. |
| [FamilyRunFibre](stable-stems/src/StemSeven/FamilyRunFibre.agda) | Deduce a spherical fibre for the map associated to a unital product. |
| [FamilyRunUnit](stable-stems/src/StemSeven/FamilyRunUnit.agda) | Conversely, obtain a unital product from a projection with spherical fibre. |
| [AlterRunPaths](stable-stems/src/StemSeven/AlterRunPaths.agda) | Normalize meridian paths and relate their concatenation to multiplication after suspension. |
| [HistRunFlip](stable-stems/src/StemSeven/HistRunFlip.agda) | Reflect source and target to reverse the Hopf invariant while preserving the suspension class. |
| [HistRunResult](stable-stems/src/StemSeven/HistRunResult.agda) | Identify the spherical-fibre condition with absolute Hopf invariant one. |
