From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells.
Require PolarChamberDrawings PhysicalCommonFaceRadii MarkedCoordinateMaps MarkedAntipode.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PhysicalPolarDrawings.
Local Notation maps:=MarkedCoordinateMaps.MarkedCoordinateMaps.maps.
Local Notation compare:=MarkedCoordinateMaps.MarkedCoordinateMaps.compare.
Local Notation normal:=SquareTriangleSectors.SquareTriangleSectors.normal_vertex.
Local Notation sign:=RotationTorsors.RotationTorsors.signs.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation A:=(sign T i).
Local Notation D:=(DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation src:=(MarkedAntipode.MarkedAntipode.draw@{Set Set} (sign T) o normal T i d).
Local Notation target:=(fun b:Bool=>@joinl Bool (Join A D) b).
Local Ltac physical f:=let p:=eval cbv beta iota zeta delta [PhysicalFlagDrawing.PhysicalFlagDrawing.map]
    in (PhysicalFlagDrawing.PhysicalFlagDrawing.map T i d) in
  lazymatch p with ?start ?ha ?hd ?c ?adj ?n ?a ?dc ?bound=>
    constr:(f _ _ _ _ (sign T) ha hd c adj n a dc bound) end.
Definition axial:maps src target:=ltac:(let f:=physical constr:(@PolarChamberDrawings.PolarChamberDrawings.axial_drawing) in
  exact (f;PhysicalFlagDrawing.PhysicalFlagDrawing.normal T i d)).
Definition diagonal:maps src target:=ltac:(let f:=physical constr:(@PolarChamberDrawings.PolarChamberDrawings.diagonal_drawing) in
  exact (f;PhysicalFlagDrawing.PhysicalFlagDrawing.normal T i d)).
Definition same:compare axial diagonal.
Proof.
 let h:=physical constr:(@PolarChamberDrawings.PolarChamberDrawings.same _) in
 exists (h (PhysicalCommonFaceRadii.PhysicalCommonFaceRadii.one T i d)).
 exact (fun _=>concat_1p _).
Defined.
End Flag.
End PhysicalPolarDrawings.
