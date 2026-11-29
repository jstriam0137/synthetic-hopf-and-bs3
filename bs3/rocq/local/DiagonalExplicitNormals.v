From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import GraphQuotient Coeq.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags DiagonalCharts.
Require ExplicitDiagonalFamily SmallHexagonAnchor HexagonSourceAtChart HexagonFlagNormalization ExplicitVertexCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalExplicitNormals.
Module V:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.
Local Notation Fcap:=ExplicitDiagonalFamily.ExplicitDiagonalFamily.cap.
Local Notation compute:=SmallHexagonAnchor.SmallHexagonAnchor.computation.
Local Notation comm:=PolarCapAnchor.PolarCapAnchor.commutes.
Local Notation j0:=HexagonFlagNormalization.HexagonFlagNormalization.diagonal_flag_equator.
Local Notation source_arc:=HexagonSourceAtChart.HexagonSourceAtChart.between.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation I:=(RotationTorsors.RotationTorsors.axes T).
Local Notation L:=(RotationTorsors.RotationTorsors.signs T).
Local Notation pole:=(RotatingDiagonal.poles T d).
Local Notation e:=(RotatingDiagonal.orientation_at_vertex T d i).
Local Notation normal:=(SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d).
Local Notation j:=(j0 T i d).
Local Notation k:=(equiv_functor_join (equiv_idmap:Bool<~>Bool) e).

Local Ltac vertex_of path:=let u:=type of path in let t:=eval cbv beta zeta in u in
 lazymatch t with @paths _ ?src _=>lazymatch src with @pr1 _ _ ?v=>exact v
 | _=>fail 1 "expected the physical vertex projection" src end end.
Let common:=source_arc T i d.
Local Ltac ends k:=let t:=type of common in lazymatch t with (ap _ (?ex ^) @ _) @ ?ey = _=>
 lazymatch ex with ap _ ?n=>lazymatch ey with ap _ ?s=>k n s end end end.
Let north:=ltac:(ends ltac:(fun n s=>exact n)).
Let south:=ltac:(ends ltac:(fun n s=>exact s)).
Let pos:=ltac:(vertex_of north).
Let neg:=ltac:(vertex_of south).
Local Ltac align x y:=lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>align f g;align a b|_=>idtac end
 | _=>first [constr_eq x y|is_const x;is_const y;unify x y|idtac] end.
Let v (bit:Bool):ltac:(let t:=type of pos in exact t).
Proof. destruct bit.
 - exact pos.
 - let t:=type of neg in let s:=type of pos in align s t. exact neg.
Defined.
Let located (bit:Bool):(v bit).1=normal bit.
Proof. destruct bit; [exact north|exact south]. Defined.
Let angle (bit:Bool):gq(v bit)=j(joinl bit).
Proof. destruct bit;reflexivity. Defined.
Let base:=ltac:(let t:=type of pos in let t':=eval hnf in t in
 lazymatch t' with @sig (FlagCells.flag_vertex (@signed_axis_presentation _ ?family)) _=>
 lazymatch family with ?labels ?context ?base0=>exact base0 end end).
Let chart:=Fcap T base.
Local Opaque HexagonMonodromy.HexagonMonodromy.b
 RotationTorsors.RotationTorsors.axes OctahedralOrbits.OctahedralOrbits.diagonals
 DiagonalCharts.RotatingDiagonal.axes_inhabited DiagonalCharts.RotatingDiagonal.others_exist
 DiagonalCharts.diagonal_color.
Local Set Printing Depth 8.
Local Ltac inspect_args x y:=
 lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>inspect_args f g;
   first [constr_eq a b|idtac "node parameter" a b] end|_=>idtac end.
Local Ltac specialize_chart f j1 a1:=
 idtac "opening diagonal cap";
 let raw:=eval cbv beta iota zeta delta [chart Fcap] in chart in
 idtac "matching cap parameters";
 lazymatch raw with @equiv_compose' _ _ _ _ (@CapExplicitFlags.CapExplicitFlags.colored ?u ?s ?hs
  (@signed_axis_presentation ?idx ?lbl) ?hv ?lab ?ed ?face _) =>
 idtac "instantiating the cap";
 let build:=constr:(f u idx s a1 hs lbl hv lab ed face) in
 let put fn value cont:=idtac "applying" value;let ty:=type of fn in lazymatch ty with forall _:?dom,_=>
 let actual:=type of value in
 first [lazymatch dom with ?a -> ?b=>lazymatch actual with ?c -> ?d=>align a c;
   let lnode:=eval hnf in b in let rnode:=eval hnf in d in
   lazymatch lnode with @sig (FlagCells.flag_vertex (@signed_axis_presentation ?i1 (?l1 ?t1 ?d1))) _=>
   lazymatch rnode with @sig (FlagCells.flag_vertex (@signed_axis_presentation ?i2 (?l2 ?t2 ?d2))) _=>
   let d1':=eval cbv delta [base] in d1 in let d2':=eval cbv delta [base] in d2 in
   align d1' d2';unify d1' d2';align l1 l2;align i1 i2 end end;
   lazymatch lnode with @sig _ (fun v=>@paths _ (?lh v) _)=>
   lazymatch rnode with @sig _ (fun v=>@paths _ (?rh v) _)=>inspect_args lh rh;align lh rh end end;
   align lnode rnode end end|idtac];
 align dom actual;idtac "checking argument";
 let res:=constr:(fn value) in idtac "checked argument";cont res end in
 let normal_vertices:=constr:(normal) in
 put build j1 ltac:(fun p1=>put p1 v ltac:(fun p2=>put p2 normal_vertices ltac:(fun p3=>
 put p3 located ltac:(fun p4=>exact (p4 angle))))) end.
Definition marked:=ltac:(let jj:=constr:(j) in let aa:=constr:(pole) in specialize_chart constr:(@V.marked) jj aa).
Definition ray:=ltac:(let jj:=constr:(j) in let aa:=constr:(pole) in specialize_chart constr:(@V.physical_ray) jj aa).
Definition on_marks:=ltac:(let jj:=constr:(j) in let aa:=constr:(pole) in specialize_chart constr:(@V.on_marks) jj aa).
Definition mixed_cell:=ltac:(let jj:=constr:(j oE k) in let aa:=constr:(L i) in specialize_chart constr:(@V.cell) jj aa).
Definition mixed_coordinates:=ltac:(let jj:=constr:(j oE k) in let aa:=constr:(L i) in specialize_chart constr:(@V.cell_coordinates) jj aa).
End Flag.
End DiagonalExplicitNormals.
