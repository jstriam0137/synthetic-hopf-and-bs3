From HoTT Require Import Basics Types.
Require PhysicalComparisonLevels PhysicalFlagCellLevels AcrossChambers.
Local Set Universe Minimization ToSet.
Module SquareMixedComposition.
Local Notation compare:=MarkedCoordinateMaps.MarkedCoordinateMaps.compare.
Local Notation run:=AcrossChambers.AcrossChambers.compare_drawings.
Section Flag.
Polymorphic Universe u. Polymorphic Constraint Set < u.
Context `{Univalence}.
Let axes:=@PhysicalComparisonLevels.PhysicalComparisonLevels.left@{u} H.
Local Ltac domain f:=let ty:=type of f in lazymatch ty with forall _:?P,_=>exact P end.
Context (T:ltac:(domain axes))(i:ltac:(domain(axes T)))(d:ltac:(domain(axes T i))).
Let left:=axes T i d.
Let middle:=@PhysicalComparisonLevels.PhysicalComparisonLevels.middle@{u} H T i d.
Let axis:=@PhysicalFlagCellLevels.PhysicalFlagCellLevels.square@{u} H T i d.
Let diag:=@PhysicalFlagCellLevels.PhysicalFlagCellLevels.diagonal@{u} H T i d.
Let polar:=ltac:(let ty:=type of middle in lazymatch ty with @compare ?X ?Y ?src ?dst ?ax ?dg=>exact dg end).
Local Opaque SignedExplicitDisks.SignedExplicitDisks.chart PhysicalFlagDrawing.PhysicalFlagDrawing.incident
 CapEquator.CapEquator.equator_equiv.
Definition from_diagonal (right:compare polar diag):compare axis diag:=run left middle right.
End Flag.
End SquareMixedComposition.
