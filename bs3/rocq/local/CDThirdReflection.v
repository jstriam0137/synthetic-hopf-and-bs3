From HoTT Require Import Basics Types Pointed Truncations Cubical.PathSquare.
From HoTT.Homotopy Require Import Suspension.
From HoTT.Spaces Require Import Spheres.
Require HopfStage CDSquareDifference CDLongitudeSign CDSignedFiller.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDThirdReflection.
Module D:=CDSquareDifference.CDSquareDifference.
Module G:=CDLongitudeSign.CDLongitudeSign.
Module F:=CDSignedFiller.CDSignedFiller.
Local Notation A0:=(Sphere@{Set} 0).
Local Notation C:=(Sphere@{Set} 1).
Local Notation B:=(Sphere@{Set} 2).
Local Notation bar:=HopfStage.complex_conj.
Local Notation lift:= (functor_susp bar).
Local Notation base:=(@North C).
Local Notation family:= (fun A:Type@{Set}=>Susp@{Set} A->D.loop2 (@North (Susp A))).
Local Definition map2_id {X:Type}{x:X}(u:D.loop2 x):ap (ap idmap) u=u.
Proof.
  refine ((concat_p1 _)^ @ concat_Ap (@ap_idmap X x x) u @ concat_1p _ @ ap_idmap u).
Defined.
Local Definition compare_map2 {X Y:Type}{f g:X->Y}(q:f=g)(x:X)(u:D.loop2 x):
  transport (@D.loop2 Y) (apD10 q x) (ap (ap f) u)=ap (ap g) u.
Proof. destruct q. reflexivity. Defined.
Local Definition natural2 `{Funext} {X Y:Type}{f g:X->Y}(h:f==g)(x:X)(u:D.loop2 x):
  transport (@D.loop2 Y) (h x) (ap (ap f) u)=ap (ap g) u :=
  transport2 (@D.loop2 Y) (apD10_path_forall f g h x)^ _ @ compare_map2 (path_forall f g h) x u.
Local Definition double_identity {A:Type@{Set}} (s:Susp@{Set} (Susp@{Set} A)):
  functor_susp (functor_susp (idmap:A->A)) s=s :=
  functor2_susp (@functor_susp_idmap A) s @ functor_susp_idmap s.

(** A family defined uniformly in the third sign type automatically
    commutes with every equivalence of those signs, by univalence. *)
Definition natural `{Univalence} (d:forall A:Type@{Set},family A)
  {A Z:Type@{Set}}(e:A<~>Z)(s:Susp@{Set} A):
  ap (ap (functor_susp (functor_susp e))) (d A s)=d Z (functor_susp e s).
Proof.
  revert Z e. srapply equiv_induction. 
  refine (natural2 double_identity North (d A s) @ map2_id (d A s) @ _).
  exact (ap (d A) (functor_susp_idmap s)^).
Defined.

Definition reflected_winding {X:Type}{z:X}(d:C->D.loop2 z)(b:d North=1):
  F.winding (d o bar) b=(F.winding d b)^.
Proof.
  unfold F.winding. rewrite ap_compose,HopfStage.conjugate_generator,ap_V.
  rewrite !inv_pp,inv_V. apply concat_pp_p.
Defined.
Definition lift_on_pi3 `{Univalence} (w:G.loop3 base):
  tr (G.map3 lift w)=tr w :> Tr 0 _.
Proof.
  exact (G.any_path lift (fun x=>G.reverse _ @ G.S.hopf_reflection x) base 1 w).
Defined.
Definition reflected_null `{Univalence} (d:C->D.loop2 base)(b:d North=1)
  (reflect:forall s,ap (ap lift) (d s)=d (bar s)):
  merely (forall s,d s=1).
Proof.
  pose (bl:=F.action_path (fun _:C=>lift) (fun _=>1) d b).
  refine (F.zero_null d b (G.sphere2_inverse_fixed base _ _)).
  refine ((lift_on_pi3 _)^ @ ap tr _).
  refine ((F.action_winding (fun _:C=>lift) (fun _=>1) d b)^ @ _).
  exact (F.homotopic bl b reflect @ reflected_winding d b).
Defined.
Definition uniform_null `{Univalence} (d:forall A:Type@{Set},family A)
  (b:d A0 North=1):merely (forall s,d A0 s=1).
Proof.
  exact (reflected_null (d A0) b (fun s=>natural d (equiv_susp_neg Empty) s)).
Defined.
End CDThirdReflection.
