From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require DiagonalGeometricCell HexagonNormalGauges.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalCellGauge.
Local Notation cell:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.cell.
Local Notation marked_cell:=MarkedCapCoordinates.MarkedCapCoordinates.marked_cell.
Local Notation geo:=DiagonalGeometricCell.DiagonalGeometricCell.geometric.

Local Notation j0:=HexagonFlagNormalization.HexagonFlagNormalization.flagged_equator.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Opaque HexagonMonodromy.HexagonMonodromy.b HexagonMonodromy.HexagonMonodromy.sub
 HexagonFlagNormalization.HexagonFlagNormalization.diagonal_flag_equator
 RotationTorsors.RotationTorsors.axes OctahedralOrbits.OctahedralOrbits.diagonals
 DiagonalCharts.RotatingDiagonal.axes_inhabited DiagonalCharts.RotatingDiagonal.others_exist
 DiagonalCharts.diagonal_color CapEquatorBeta.CapEquatorBeta.equator_graph_vertex.
Local Ltac align x y:=tryif constr_eq x y then idtac else lazymatch x with ?g ?a=>lazymatch y with
 ?k ?b=>align g k;align a b|_=>idtac end|_=>first [is_const x;is_const y;unify x y|idtac] end.
Local Ltac compute_at bit:=
 let physical:=constr:(geo T i d) in
 let c:=eval cbv beta iota zeta delta [geo] in physical in
 lazymatch c with @cell _ _ _ _ _ _ ?hv _ _ _ _ _ _ _ _=>
 let form:=eval cbv beta iota zeta delta [geo cell marked_cell pr2] in (physical.2 bit) in
 lazymatch form with ?pre @ (@ap _ _ ?draw _ _ (?s @ (?unit @ ?tail)))=>
 let h:=constr:(HexagonNormalGauges.HexagonNormalGauges.computes T i d hv bit) in
 let tt:=type of h in let eq:=eval cbv beta iota zeta in tt in
 lazymatch eq with ?g = (@ap _ _ ?reading _ _ ?beta) @ ?ht=>
 lazymatch s with @ap _ _ ?expected _ _ ?beta'=>
 let x:=lazymatch reading with context[@equiv_fun _ _ ?j]=>j end in
 let y:=lazymatch expected with context[@equiv_fun _ _ ?j]=>j end in
 let x':=eval cbv beta zeta delta [j0] in x in let y':=eval cbv beta zeta delta [j0] in y in
 align x' y';unify x' y';unify beta beta';
 let proof:=constr:(ap (fun arc=>pre @ ap draw arc) (whiskerL s (concat_1p tail) @ h^)) in
 exact (proof:physical.2 bit=pre @ ap draw g)
 end end end end.
Definition north:=ltac:(compute_at constr:(true)).
Definition south:=ltac:(compute_at constr:(false)).
End Flag.
End DiagonalCellGauge.
