From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require Import ProjectivePlane UniversalAxis.
Require MarkedMixedCoordinates NormalizedGeometricRay FlagAngleTransport.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MixedToNormalizedRays.
Module K:=MarkedMixedCoordinates.MarkedMixedCoordinates.
Module M:=MarkedCoordinateMaps.MarkedCoordinateMaps.
Module R:=MarkedAngularReading.MarkedAngularReading.
Module G:=NormalizedGeometricRay.NormalizedGeometricRay.
Module O:=OrientedCapComparison.OrientedCapComparison.
Definition cancel_right {Y:Type}{x y z:Y}(p:x=y)(s:y=z)(t:x=z)(w:p@s=t):p=t@s^.
Proof. destruct s. exact ((concat_p1 _)^ @ w @ (concat_p1 _)^). Defined.
Section Comparison.
Universe i.
Context `{Univalence}{X:Set}{src:Bool->X}{T U:two_point_sets@{i Set Set Set}}(p:T=U)(e:T.1<~>U.1)
 (labels:FlagAngleTransport.FlagAngleTransport.labels_change p==e)
 (C:Set)(j:Join Bool U.1<~>C)(f:X->Join T.1 (Join Bool T.1))(g:X->Join U.1 (Join Bool U.1))
 (n:forall b,f(src b)=joinr(joinl b))(d:forall b,g(src b)=joinr(joinl b)).
Let sm:M.maps src (fun b=>@joinr T.1 (Join Bool T.1) (joinl b)):=(f;n).
Let hm:M.maps src (fun b=>@joinr U.1 (Join Bool U.1) (joinl b)):=(g;d).
Context (m:M.maps src (fun b=>@joinr U.1 C (j(joinl b))))(reading:R.read j m=hm).
Let begin:=K.compare e j sm m (FlagAngleTransport.FlagAngleTransport.labels_change p) labels.
Definition mixed:Type:=ltac:(let t:=type of begin in lazymatch t with ?dom->_=>exact dom end).
Context (h:mixed).
Let pair:=begin h.
Let normal:=@joinl Bool (Join U.1 U.1).
Let turn:=equiv_trijoin_twist Bool U.1 U.1.
Let flip:=equiv_functor_join (equiv_idmap:Bool<~>Bool) (equiv_join_sym U.1 U.1).
Let diagonal (v:M.maps src (fun b=>@joinr U.1 (Join Bool U.1) (joinl b))):=
 M.pull normal flip (M.pull normal turn v).
Let move:=ap diagonal reading.
Let same:=M.to_path pair.
Local Opaque M.pull M.post equiv_trijoin_twist.
Let total:=ltac:(let t:=type of same in let l:=type of move in
 lazymatch t with _ = ?a=>lazymatch l with ?b = _=>
 let u:=eval cbv beta iota zeta delta [diagonal normal flip turn] in a in
 let v:=eval cbv beta iota zeta delta [diagonal normal flip turn] in b in
 let rec align x y:=lazymatch x with ?f ?a=>lazymatch y with ?k ?b=>align f k;align a b|_=>idtac end
 | _=>first [constr_eq x y|is_const x;is_const y;unify x y|idtac] end in align u v; exact (M.from_path (same @ move)) end end).
Local Transparent M.pull M.post.
Definition homotopy:O.axial_geometry p f==O.diagonal_geometry (U:=U) g:=total.1.
Definition at_ray (b:Bool):homotopy(src b)=G.axial_ray p b (n b) @ (G.diagonal_ray b (d b))^:=
 cancel_right _ _ _ (total.2 b).
End Comparison.
End MixedToNormalizedRays.
