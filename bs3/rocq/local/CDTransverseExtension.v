(** Extend an equatorial map across a triple join by coning its values to
    each third vertex.  A path of equatorial maps then supplies a chosen
    sweep with explicit equatorial restriction and stationary vertices. *)
From HoTT Require Import Basics Types Pointed Homotopy.Join Homotopy.Join.TriJoin.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDTransverseExtension.
Section Axis.
Context (A B C:Type).
Let Q:=Join A B.
Let Y:=TriJoin A B C.
Definition plane:Q->Y:=Join_rec join1 join2 join12.
Definition axis (k:C):Y:=join3 k.
Definition cone (k:C)(z:Q):plane z=axis k.
Proof.
  revert z. snapply Join_ind.
  - intro a. exact (join13 a k).
  - intro b. exact (join23 b k).
  - intros a b. transport_paths Fl. unfold plane. rewrite Join_rec_beta_jglue.
    exact (join123 a b k)^.
Defined.
Definition datum (f:Q->Q):TriJoinRecData A B C Y.
Proof.
  srapply Build_TriJoinRecData.
  - intro a. exact (plane (f (joinl a))).
  - intro b. exact (plane (f (joinr b))).
  - exact axis.
  - intros a b. exact (ap (plane o f) (jglue a b)).
  - intros a k. exact (cone k (f (joinl a))).
  - intros b k. exact (cone k (f (joinr b))).
  - intros a b k.
    refine (whiskerR (ap_compose f plane (jglue a b)) _ @ _).
    refine (concat_Ap (cone k) (ap f (jglue a b)) @ _).
    exact (whiskerL _ (ap_const _ _) @ concat_p1 _).
Defined.
Definition extend (f:Q->Q):Y->Y:=trijoin_rec (datum f).
Definition equator (f:Q->Q)(z:Q):extend f (plane z)=plane (f z).
Proof.
  revert z. snapply Join_ind_FFlFr; try reflexivity. intros a b.
  apply equiv_p1_1q. unfold plane at 1. rewrite Join_rec_beta_jglue.
  exact (trijoin_rec_beta_join12 (datum f) a b).
Defined.
Definition sweep {f g:Q->Q}(p:f=g)(y:Y):extend f y=extend g y:=
  ap (fun v=>extend v y) p.
Definition equator_sweep {f g:Q->Q}(p:f=g)(z:Q):
  sweep p (plane z) @ equator g z=equator f z @ ap plane (ap10 p z).
Proof. destruct p. exact (concat_1p_p1 _). Defined.
Definition fixes_axis {f g:Q->Q}(p:f=g)(k:C):sweep p (axis k)=1.
Proof. destruct p. reflexivity. Defined.
End Axis.
End CDTransverseExtension.
