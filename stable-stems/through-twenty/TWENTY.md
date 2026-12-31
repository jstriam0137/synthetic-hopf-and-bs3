# Selecting the generator of the twentieth stem

[TwentyExplicit](src/TwentyExplicit.agda) is the entry point. Its equivalences use one choice of generator throughout. In the first two rows, k is a natural number.

| Definition | Result |
|---|---|
| `twentieth-stem k` | ℤ/24 ≃ π₄₂₊ₖ(S²²⁺ᵏ) |
| `section k` | ℤ/24 ≃ π₂₀ of the sphere spectrum truncated through degree 20 + k |
| `generator` | g in π₆₆(S⁴⁶), the image of 1 at k = 24 |
| `binary` | 9g = x, the selected generator of the subgroup of order eight |
| `involution` | 12g = κν² |
| `ternary` | 16g = u, the stabilized generator of the subgroup of order three |

The [uniform certificate](statements/VerifyClassification.agda) includes `twenty-at-one`. This checks by reflexivity that its stable chart at k = 24 sends 1 to g. For an unstable sphere, use the [diagonal](statements/VerifyTwenty.agda) or the [computable table](statements/SphereClassification.agda).

## Why a second halving is needed

The [2-primary calculation](src/TwentyBinaryChart.agda) proves that a marked chart exists. This already determines the group up to isomorphism. It also lets us reason about doubles and kernels of multiplication without fixing a generator.

In the cyclic group of order eight there are four elements x with 4x = κν². All four occur in the [fourfold bracket](src/TwentyConeOrbit.agda). The [first halving](src/TwentyChosenHalf.agda) selects h with 2h = κν², initially on S²². The equation 2x = h leaves two candidates, x and x + κν². The [calculation of doubles](src/TwentyMarkedDoubles.agda) is where the earlier existence theorem enters the explicit construction.

The key is to make the value of x independent of the auxiliary choices in a particular construction. That still leaves two distinct algebraic solutions of 2x = h.

## Following the choice through the proof

Start at [TwentySelectedRoot](src/TwentySelectedRoot.agda). The function `over` takes a twelve-stage Adams tower and returns a pair consisting of x and a proof of 2x = h. The files below explain how this works. A *track* here is a path between maps. A nullhomotopy is a track to the constant map.

1. **Fix the comparison spaces.** [ChosenProbe](src/ChosenProbe.agda) fixes the comparison fibre independently of the tower. [ProbeWideMark](src/ProbeWideMark.agda) provides the larger test. [ProbeContext](src/ProbeContext.agda) records how these tests relate to the third stage of a tower. A choice of lift and a path identifying its restriction must be compared together.
2. **Control the changes of nullhomotopy.** The [degree-60 retraction](src/ProbeR43Retraction.agda) chooses preimages after splitting off the kernel. [ProbeRotationCalibration](src/ProbeRotationCalibration.agda) transfers the resulting condition to the rotated entry. The [lower lifts](src/ProbeLowerStart.agda) and the [joint component](src/ProbeJointComponent.agda) retain the comparison path as well as the lift. [ProbeClosedComponent](src/ProbeClosedComponent.agda) supplies the initial data from the tower.
3. **Compare the two readings.** In [ProbeStableCalibration](src/ProbeStableCalibration.agda), `balance` expresses the sum of the two discrepancies as a single reference value in degree 63. When this value vanishes, [`ZeroSum.paired`](src/BinaryFrames.agda) gives `iff`. If one pair of readings agrees, so does the other.
4. **Prove that the value descends.** [ProbeCommonBranches](src/ProbeCommonBranches.agda) compares the resulting homotopy classes. [ProbeBranchEvaluation](src/ProbeBranchEvaluation.agda) uses this equality for representatives of the same data. The [change of the sixth track](src/ProbeSwitchScore.agda) preserves the degree-59 measurement on the test. [ProbeFinalBridge](src/ProbeFinalBridge.agda) matches the labels of two lifts, and [ProbeFinalSelection](src/ProbeFinalSelection.agda) descends the evaluation to the selected component.
5. **Remove the tower parameter.** [StableTowerUniqueness](src/StableTowerUniqueness.agda) proves that any two towers with these fixed data are merely equal. The type `Solution` in [TwentySolution](src/TwentySolution.agda) is a set. Equality of its elements is a proposition, so the mere path between towers suffices to show their outputs agree. [Descent](src/ConnectedChoice.agda) factors the map into `Solution` through the propositional truncation of the tower type. Applying it to the existence proof gives the required pair. The lemma `agrees` identifies this pair with `over t` for every tower t.

## Checking the Steenrod calculations

The comparisons require paths of operations before passing to cohomology. The lemma [`adem`](src/PointwiseAdemNormalForm.agda) evaluates the mod-2 binomial coefficients, drops zero terms and replaces Sq⁰ by the identity. It retains the order of the surviving terms. For example, [`two-two`](src/PointwiseAdem.agda) is the specialization to Sq²Sq² = Sq³Sq¹ on a class of degree 52.

Once we are in reduced cohomology, [CohomologyAdem](src/CohomologyAdem.agda) checks identities by cancellation. Its type `Term d n` describes a word taking degree d to degree n. For example, [`Third.paired`](src/ProbeAdem.agda) proves the same identity on a degree-51 class u.

```agda
paired u = AtClass.same 10 51 u (word (2 ∷ 2 ∷ [])) (word (3 ∷ 1 ∷ [])) refl
```

Here 10 bounds the number of Adem reductions per word. Both words must end in degree 55. The final `refl` checks that the two expansions cancel modulo two. The lemmas `zero` and `split` similarly handle vanishing and equality to a sum.

## Reassembling the integral chart

The [Chinese remainder equivalence](src/CoprimeCyclic.agda) sends 1 to (1, 1) modulo (8, 3). The residues of 9, 12 and 16 are (1, 0), (4, 0) and (0, 1). Combining the selected x with the [3-primary marking](src/TwentyOddChart.agda) therefore gives the three identities in the table. [TwentyDiagonal](src/TwentyDiagonal.agda) transports this choice to every sphere from S⁷ onwards. The smaller spheres use their own explicit charts.

[All groups in stems 14–20](UNSTABLE.md) · [Proof guide](README.md) · [How to check the statements](../../SUMMARY.md)
