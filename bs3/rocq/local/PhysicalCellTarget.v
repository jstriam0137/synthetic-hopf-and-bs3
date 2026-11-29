From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require OctahedralCellComparison PhysicalFlagCellLevels.
Local Set Universe Minimization ToSet.
Module PhysicalCellTarget.
Section Flag.
Polymorphic Universe a b. Polymorphic Constraint Set < a, a < b.
Context `{Univalence}.
Let target:=@OctahedralCellComparison.OctahedralCellComparison.mixed@{a b Set Set Set} H.
Local Ltac domain f:=let t:=type of f in lazymatch t with forall _:?X,_=>exact X end.
Context (T:ltac:(domain target))(i:ltac:(domain (target T)))(d:ltac:(domain (target T i))).
Let square:=@PhysicalFlagCellLevels.PhysicalFlagCellLevels.square@{a} H T i d.
Let diagonal:=@PhysicalFlagCellLevels.PhysicalFlagCellLevels.diagonal@{a} H T i d.
Local Opaque SquareGeometricCell.SquareGeometricCell.geometric DiagonalGeometricCell.DiagonalGeometricCell.geometric
 MarkedCoordinateMaps.MarkedCoordinateMaps.compare MarkedCoordinateMaps.MarkedCoordinateMaps.post
 MarkedCoordinateMaps.MarkedCoordinateMaps.pull MarkedAntipode.MarkedAntipode.draw
 SquareTriangleSectors.SquareTriangleSectors.normal_vertex DiagonalCharts.RotatingDiagonal.orientation_at_vertex
 functor_join join_sym.
Local Strategy expand [MarkedPolarCells.MarkedPolarCells.cell
 PhysicalPolarCells.PhysicalPolarCells.square PhysicalPolarCells.PhysicalPolarCells.diagonal].
Definition into_mixed (h:MarkedCoordinateMaps.MarkedCoordinateMaps.compare square diagonal):target T i d:=h.
End Flag.
End PhysicalCellTarget.
