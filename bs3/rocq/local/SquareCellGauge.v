From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require SquareGeometricCell SquareNormalGauges.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareCellGauge.
Module V:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.
Module C:=MarkedCapCoordinates.MarkedCapCoordinates.
Local Notation sq:=SquareGeometricCell.SquareGeometricCell.geometric.
Definition angle_code {X:Type}{x y z:X}(s:x=y)(t:y=z)(g:x=z)(p:g=s @ t):
 s @ (1 @ t)=g:=whiskerL s (concat_1p t) @ p^.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Ltac params physical k:=let m:=eval cbv beta iota zeta delta [sq] in physical in
 lazymatch m with @V.cell ?u ?I ?S ?A ?hs ?L ?hv ?lab ?ed ?fc ?j ?v ?n ?located ?angle=>k hv angle end.
Local Opaque FlagNormalChart.FlagNormalChart.axis_flag_equator CapEquator.CapEquator.equator_equiv
 CapEquatorBeta.CapEquatorBeta.equator_graph_vertex AxisCharts.axis_edge AxisCharts.axis_color
 EquatorPolygon.square_nodes RotationTorsors.RotationTorsors.signs.
Local Ltac equate_chart_heads a b:=
 let rec head t:=lazymatch t with ?f ?x=>head f|_=>t end in
 let l:=lazymatch a with context[@equiv_fun _ _ ?j]=>j end in
 let r:=lazymatch b with context[@equiv_fun _ _ ?j]=>j end in
 let f:=head l in let g:=head r in unify f g;unify l r.
(** Keep the cell and the gauge in the same universe instance before
    specializing the comparison at a sign. *)
Definition computes (b:Bool):=ltac:(
 let physical:=constr:(sq T i d) in
 let m:=eval cbv beta iota zeta delta [sq V.cell C.marked_cell pr2] in (physical.2 b) in
 lazymatch m with ?pre @ (@ap _ _ ?draw _ _ (?s @ (?unit @ ?tail)))=>
 params physical ltac:(fun hv angle=>
 let h:=constr:(SquareNormalGauges.SquareNormalGauges.computes T i d hv b) in
 lazymatch type of h with ?g = (@ap _ _ ?inverse _ _ ?beta) @ ?ht=>
 lazymatch s with @ap _ _ ?inverse' _ _ ?beta'=>
 equate_chart_heads inverse inverse';unify beta beta';
 let proof:=constr:(ap (fun arc=>pre @ ap draw arc) (angle_code s tail g h)) in
 exact (proof:physical.2 b=pre @ ap draw g) end end) end).
End Flag.
End SquareCellGauge.
