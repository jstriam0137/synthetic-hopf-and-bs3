From HoTT Require Import Basics Types.
Require SquarePhysicalChart ChamberFaceWitness.
Local Set Universe Minimization ToSet.
Module SquarePhysicalFaces.
Local Notation premise:=SortedPhysicalComparison.SortedPhysicalComparison.boundary_condition.
Local Notation chart:=SquarePhysicalChart.SquarePhysicalChart.on_vertices.
Local Notation radius:=PolarChamberDrawings.PolarChamberDrawings.axial.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Definition boundary:Type:=ltac:(let t:=type of (chart T i d) in lazymatch t with forall _: ?goal,_=>exact goal end).
Definition verified:boundary.
Proof.
 unfold boundary.
 lazymatch goal with |- @premise ?hu ?I ?S ?N ?A ?D ?L ?hs ?ha ?hd ?hv ?lab ?ed ?fc ?c ?adj ?pole ?ok ?dest ?rs ?faces=>
 lazymatch rs with @radius _ _ _ _ _ _ _ _ _ ?north ?a ?j ?bound=>
 exact (@ChamberFaceWitness.ChamberFaceWitness.axial hu I N A D L ha hd hv
  (OctahedralCellCharts.OctahedralCellCharts.rank_graph T) hs lab ed fc c adj ok north a j bound (fun _=>1))
 end end.
Defined.
End Flag.
End SquarePhysicalFaces.
