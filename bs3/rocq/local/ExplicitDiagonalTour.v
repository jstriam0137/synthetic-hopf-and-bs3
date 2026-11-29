From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Homotopy Require Import Join.
Require HexagonSourceAtChart ExplicitDiagonalSetup ExplicitDiagonalMark.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitDiagonalTour.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Section Flag.
Context `{Univalence}(T:O.R.base)(i:O.R.axes T)(d:O.M.diagonals T).
Let marked:=fun b=>MarkedAntipode.MarkedAntipode.draw@{Set Set} (O.R.signs T)
 (SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d b).
Local Opaque ExplicitDiagonalSetup.ExplicitDiagonalSetup.positive_type
 O.R.rotation_group O.R.axes O.R.signs O.W.sign_chart SignedFlags.signed_axis_sphere
 ColoredCaps.ColoredCaps.flag_point HexagonMonodromy.HexagonMonodromy.b HexagonMonodromy.HexagonMonodromy.sub.
Let at_nodes:=ExplicitDiagonalSetup.ExplicitDiagonalSetup.at_nodes T i d
 (ExplicitDiagonalMark.ExplicitDiagonalMark.positive T i d).
Local Ltac align x y:=tryif constr_eq x y then idtac else lazymatch x with
 ?f ?a=>lazymatch y with ?g ?b=>align f g;align a b|_=>idtac end
 | _=>first [is_const x;is_const y;unify x y|idtac] end.
Local Ltac arc k:=let t:=type of (HexagonSourceAtChart.HexagonSourceAtChart.between T i d) in lazymatch t with (ap _ (?ex ^) @ _) @ ?ey = ?move=>
 k move ex ey end.
Local Transparent SignedAntipode.signed_axis_antipode.
Local Opaque SignedAntipode.sign_reversal_path.
Let with_points:=at_nodes marked.
Let with_move:=ltac:(arc ltac:(fun move ex ey=>exact (with_points move))).
Let with_north:=ltac:(arc ltac:(fun move ex ey=>exact (with_move ex))).
Let with_south:=ltac:(arc ltac:(fun move ex ey=>exact (with_north ey))).
Let matching:ltac:(let t:=type of with_south in lazymatch t with forall _:?needed,_=>exact needed end).
Proof. let g:=match goal with |- ?p=>p end in
 let between:=constr:(HexagonSourceAtChart.HexagonSourceAtChart.between T i d) in let h:=type of between in
 lazymatch g with (_ @ ?move1) @ _ = _=>lazymatch h with (_ @ ?move2) @ _ = _=>
 align move1 move2 end end; exact between.
Defined.
Definition explicit_certificate:=with_south matching.
Local Ltac reading k:=let t:=type of explicit_certificate in
 lazymatch t with @FlagCertificateComparison.FlagCertificateComparison.certificate
   _ _ _ _ _ _ (?in_normal ?src (?marked ?src' ?labels ?equivalence ?ray))=>
   k labels equivalence ray end.
Definition read:=ltac:(reading ltac:(fun labels e ray=>exact e)).
Definition ray:=ltac:(reading ltac:(fun labels e path=>exact path)).
End Flag.
End ExplicitDiagonalTour.
