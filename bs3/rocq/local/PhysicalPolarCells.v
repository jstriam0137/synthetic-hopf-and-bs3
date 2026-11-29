From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require SquareGeometricCell DiagonalGeometricCell MarkedPolarCells.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PhysicalPolarCells.
Local Notation maps:=MarkedCoordinateMaps.MarkedCoordinateMaps.maps.
Local Notation compare:=MarkedCoordinateMaps.MarkedCoordinateMaps.compare.
Local Notation mixed:=MarkedPolarCells.MarkedPolarCells.cell.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation normal:= (SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d).
Local Notation signs:= (RotationTorsors.RotationTorsors.signs T).
Local Notation axis:=(signs i).
Local Notation pole:=(DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation orientation:=(DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i).
Let src:=MarkedAntipode.MarkedAntipode.draw@{Set Set} signs o normal.
Let dst (b:Bool):Join Bool (Join axis pole):=joinl b.
Definition square:maps src dst:=
 mixed src (idmap:Bool->Bool) (functor_join (idmap:Bool->Bool) (functor_join (idmap:axis->axis) orientation))
   (SquareGeometricCell.SquareGeometricCell.geometric T i d).
Definition diagonal:maps src dst:=
 mixed src (idmap:Bool->Bool) (functor_join (idmap:Bool->Bool) (join_sym pole axis))
   (DiagonalGeometricCell.DiagonalGeometricCell.geometric T i d).
Definition comparison (drawing:maps src dst)(s:compare drawing square)(t:compare drawing diagonal):compare square diagonal:=
 MarkedPolarCells.MarkedPolarCells.through square diagonal drawing s t.
End Flag.
End PhysicalPolarCells.
