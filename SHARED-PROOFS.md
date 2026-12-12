# Shared proofs in the stable stems and BS³

This development extends the [consolidation](CONSOLIDATION.md). Historical manifests and measurements describe their original inputs. Use the current [stem build guide](stable-stems/README.md), [source inventory](stable-stems/sources.json), [cold receipt](stable-stems/docs/cold-summary.json) and [earlier Whitehead migration](stable-stems/abstraction.json).

The [build runner](stable-stems/tools/fast.py) now lets a waiting priority stage start before lower-priority work consumes its reservation. For dependency sets of 550 to 899 modules it also uses a smaller heap growth factor. The same 49 stages check all 19 stem clients with the same compiler, job limit and memory budget.

## Whitehead squares

[HopfKernel.WhiteheadSquare](stable-stems/src/HopfKernel/WhiteheadSquare.agda) replaces three calculations. For positive sphere dimensions, `cross-unit` shows that the external product of the two fundamental classes has coordinate one in the library's top-degree isomorphism. It starts at the circle and suspends the left factor.

The [Cubical license](grid/hopf-invariant-one/notices/Cubical-LICENSE) corresponds to the historical license reference in the Agda source. In the standalone ZIP it is at `notices/grid/hopf-invariant-one/notices/Cubical-LICENSE`.

For an even sphere of dimension d ≥ 2, the two axis restrictions of the lower cofiber class agree with the fundamental class. On the product the restricted class is therefore x + y. Its square is twice the mixed product. The two pure squares vanish by dimensionality, and the two mixed products agree by graded commutativity. Comparing the top cohomology coordinates accounts for the undetermined sign.

The parameter r is d − 2. `Whitehead` accepts a pointed isomorphism of the source sphere with the join. `Standard` supplies the reindexed library chart. In dimensions four, six and eight, use the following modules for the original attaching maps. They all export `whitehead-invariant-signed` and `whitehead-invariant`.

| Earlier import | Open after importing `HopfKernel.WhiteheadSquare as Squares` |
|---|---|
| `FourSphereWhiteheadInvariant` | `Squares.Four` |
| `StemSeven.WhiteheadSix` | `Squares.Six` |
| `StemSeven.Whitehead` | `Squares.Eight` |

For example, the degree-six case can be used as follows.

```agda
import HopfKernel.WhiteheadSquare as Squares
open Squares.Six using (whitehead-invariant-signed ; whitehead-invariant)
```

All direct imports in this repository have been updated. The intermediate `CupSquare` and Mayer–Vietoris module paths were implementation details. External users of those paths should use the named lemmas in `Fold` and `Whitehead`. The current proof gives the signed disjunction and the absolute value. It makes no uniform positive choice of orientation.

## BS³

In [TwoPoleFixedActionSquare](bs3/agda/project/SyntheticGeometry/BS3/Selected/TwoPoleFixedActionSquare.agda) changing a marking extends a square at its last edge. This separates reindexing from the concrete marking calculations. [CarrierCircleFixedSteps](bs3/agda/project/SyntheticGeometry/BS3/Selected/CarrierCircleFixedSteps.agda) applies the comparison to both the core and the plane. The public paths and endpoints remain available.

## Marked low stems

[TwoClassGroup.Covered](stable-stems/src/TwoClassGroup.agda) starts with a group, a candidate generator a and a proof that every element is either the unit or a. Applying this dichotomy to a² and cancelling proves the exponent bound even when a is the unit. The nonzero hypothesis enters only in `At`, which constructs a marked isomorphism from ℤ/2. The [first stem](stable-stems/src/StableStems/ClassicalLow.agda) now uses the same construction as the second and sixth.

[SecondSuspension.Critical](stable-stems/src/SecondSuspension.agda) gives the suspension isomorphism in degree 2d − 1 for a sphere of dimension d ≥ 2 with a unital multiplication and invertible translations. Its unit may differ from the standard base point. The existing `Split` name specializes it to dimension three.

[Chart](stable-stems/src/StemSeven/Cyclic120.agda) proves cyclic generation, detection of divisibility and division by a factor of the order. [Even](stable-stems/src/StemSeven/EvenPart.agda) identifies the subgroup of doubles in any positive even order under the stated inclusion and omission hypotheses. Its marked element maps to twice the ambient generator. These general lemmas replace the checks at orders 120 and 240.

The [Rocq supplement](bs3/supplements/rocq-stems/README.md) gives an independent proof for η and η². It uses the BS³ action to show that the folded James boundary acts trivially on π₄. This proves injectivity of suspension from π₄(S²) to π₅(S³).
