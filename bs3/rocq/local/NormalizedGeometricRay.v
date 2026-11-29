From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
Require Import ProjectivePlane UniversalAxis FlagFrameIsotopy.
Require GeometryRayAlgebra FlagAngleTransport OrientedDiagonalChart OrientedCapComparison.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module NormalizedGeometricRay.
Module A:=FlagAngleTransport.FlagAngleTransport.
Module C:=OrientedCapComparison.OrientedCapComparison.
Module D:=OrientedDiagonalChart.OrientedDiagonalChart.
Module G:=GeometryRayAlgebra.GeometryRayAlgebra.
Definition normal_angle `{Univalence}(T:two_point_sets)(b:Bool):polar_sphere (A.based T):=
 joinr (A.canonical T (joinl b)).
Definition label_ray `{Univalence}{T U:two_point_sets}(p:T=U)(b:Bool):
 transport polar_sphere (ap A.based p) (normal_angle T b)=normal_angle U b.
Proof. destruct p. reflexivity. Defined.
Definition label_ray_computes `{Univalence}{T U:two_point_sets}(p:T=U)(b:Bool):
 A.transported_sphere p (joinr (joinl b))=label_ray p b.
Proof. destruct p. reflexivity. Defined.
Local Definition fixed_ray `{Univalence}(U:two_point_sets)(Y:Type)
 (a:Join Bool U.1->Y)(b:Bool):D.oriented_isotopy U Y a (joinl b)=1.
Proof. reflexivity. Defined.
Section Rays.
Universe i.
Context `{Univalence}{T U:two_point_sets@{i Set Set Set}}(p:T=U).
Local Notation V:=(trunctype_type U.1).
Local Notation turn:=(equiv_trijoin_twist Bool V V).
Local Notation flip:=(equiv_functor_join (equiv_idmap:Bool<~>Bool) (equiv_join_sym V V)).
Let relabel:=functor_join (A.labels_change p) (functor_join (idmap:Bool->Bool) (A.labels_change p)).
Definition axial_ray (b:Bool){s:Join T.1 (Join Bool T.1)}(n:s=joinr (joinl b)):
  turn^-1 (relabel s)=joinl b:=G.back turn (joinl b) (ap relabel n).
Definition diagonal_ray (b:Bool){t:Join U.1 (Join Bool U.1)}(d:t=joinr (joinl b)):
  flip^-1 (turn^-1 t)=joinl b:=G.back flip (joinl b) (G.back turn (flip (joinl b)) d).

Context {X:Type}(f:X->Join T.1 (Join Bool T.1))(g:X->Join U.1 (Join Bool U.1)).
Context (h:C.axial_geometry p f==C.diagonal_geometry (U:=U) g).
Context (x:X)(b:Bool)(n:f x=joinr (joinl b))(d:g x=joinr (joinl b)).
(** Read all four maps from the given comparison so that both caps use
    the same universe instances of the sphere and its polar coordinates. *)
Let comp:=C.compare_geometry p f g h x.
Local Ltac terminal k:=let t:=type of comp in
 lazymatch t with _ = ?s (?fn (g x)) => k s fn end.
Local Ltac initial k:=let t:=type of comp in
 lazymatch t with ?trn (?fn (f x)) = _ => k trn fn end.
Local Ltac pieces k:=
 let t:=eval cbv beta zeta delta [comp C.compare_geometry] in comp in
 lazymatch t with (((?ai @ @ap _ _ ?co _ _ _) @ (?iso ?z)) @ ?di)=>k ai co iso di end.
Local Definition last:=ltac:(terminal ltac:(fun s fn=>exact (ap s (ap fn d)))).
Local Definition first:=ltac:(initial ltac:(fun trn fn=>exact (ap trn (ap fn n)))).
Local Definition transported:=ltac:(pieces ltac:(fun ai co iso di=>
 let z:=eval cbv beta zeta delta [C.axial_image] in ai in
 lazymatch z with (?lab (f x)) @ _ =>exact (lab (joinr (joinl b))) end)).
Local Definition diagonal_read:=ltac:(terminal ltac:(fun s fn=>
 exact (G.diagonal s fn turn flip (joinl b) d)^)).
(** On either marked ray the quarter-turn homotopy fixes the normal.
    The remaining path transports the axial ray under the change of labels. *)
Local Definition pasted (at_ray:h x=axial_ray b n @ (diagonal_ray b d)^):
 comp @ last=first @ transported.
Proof.
 pieces ltac:(fun ai co iso di=>
  let lemma:=constr:(G.paste co _ iso (axial_ray b n) (diagonal_ray b d) ai di last diagonal_read) in
  unfold comp,C.compare_geometry; rewrite at_ray; refine (lemma @ _)).
 lazymatch goal with |- (?r @ (@D.oriented_isotopy _ ?V ?Y ?a _)) = _ =>
   refine (ap (concat r) (fixed_ray V Y a b) @ concat_p1 r @ _)
 end.
 cbv beta zeta iota delta [first transported C.axial_image D.coordinate axial_ray relabel].
 lazymatch goal with
 | |- ((?start @ (@ap _ _ ?fn _ _ _)) @ (@ap _ _ _ _ _ (@G.back _ _ ?e ?a _ ?q))) = _ =>
    refine (concat_pp_p _ _ _ @ _);
    refine (ap (concat start) (G.axial fn e a q) @ _)
 end.
 lazymatch goal with
 | |- (?lab (f x)) @ (@ap _ _ ?fu _ _ (@ap _ _ ?ren _ _ n)) =
      (@ap _ _ ?trn _ _ (@ap _ _ ?ft _ _ n)) @ _ =>
    exact (G.natural ft trn ren fu lab n)
 end.
Defined.
(** This statement spells out the two paths obtained by reading the raw
    vertices through the normalized pole charts. *)
Definition compare (at_ray:h x=axial_ray b n @ (diagonal_ray b d)^):
 C.compare_geometry p f g h x @
   ap (D.switch_poles (A.based U)) (ap (functor_join (idmap:U.1->U.1) (A.canonical U)) d)=
 ap (transport polar_sphere (ap A.based p)) (ap (functor_join (idmap:T.1->T.1) (A.canonical T)) n)
   @ A.transported_sphere p (joinr (joinl b)) :=
 pasted at_ray.
End Rays.
End NormalizedGeometricRay.

