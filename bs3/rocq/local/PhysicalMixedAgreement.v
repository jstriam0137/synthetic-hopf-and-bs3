From HoTT Require Import Basics Types.
Require SquareMixedComposition PhysicalDiagonalComparisonLevel.
Local Set Universe Minimization ToSet.
Module PhysicalMixedAgreement.
Section Flag.
Polymorphic Universe u. Polymorphic Constraint Set < u.
Context `{Univalence}.
Let from_diagonal:=@SquareMixedComposition.SquareMixedComposition.from_diagonal@{u Set Set Set Set Set Set Set} H.
Local Ltac domain f:=let ty:=type of f in lazymatch ty with forall _:?P,_=>exact P end.
Context (T:ltac:(domain from_diagonal))(i:ltac:(domain(from_diagonal T)))(d:ltac:(domain(from_diagonal T i))).
Local Opaque SignedExplicitDisks.SignedExplicitDisks.chart PhysicalFlagDrawing.PhysicalFlagDrawing.incident
 CapEquator.CapEquator.equator_equiv.
Definition comparison:=from_diagonal T i d (@PhysicalDiagonalComparisonLevel.PhysicalDiagonalComparisonLevel.right@{u} H T i d).
End Flag.
End PhysicalMixedAgreement.
