From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy.HSpace Require Import Core.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT Require Import Truncations.
From HoTT.Spaces Require Import Spheres.
Require DeloopedCoherence HopfStage.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Module QuaternionicMultiplicationComparison.
Module C := DeloopedCoherence.DeloopedCoherence.

Section Comparison.
Context `{Univalence} {B:pType} (e:psphere 3 <~>* loops B).
Local Notation sphere := (psphere 3).
Local Notation m := (@hspace_op sphere (HopfStage.sphere3_hspace)).

(** A nullhomotopy into a constant map can be based by adjusting every
    component by the same loop. This also works for pointed mapping spaces. *)
Local Definition based_null {X Y:pType} (f:X ->* Y) (h:forall x, f x=point Y) :
  f = pconst.
Proof.
  apply path_pforall.
  refine (@Build_pHomotopy X (pfam_const Y) f pconst
    (fun x=>(h x @ (h (@point _ (ispointed_type X)))^) @ point_eq f) _).
  cbn. rewrite concat_pV, concat_1p, concat_p1. reflexivity.
Defined.

Local Definition cancel {X:Type}{a b:X}{p q:a=b} (h:q=p) : p^ @ q=1 :=
  whiskerL p^ h @ concat_Vp p.

Definition difference (x y:sphere) : loops B := (e x @ e y)^ @ e (m x y).
Local Definition right_unit (x:sphere) : difference x (point sphere)=1.
Proof.
  apply cancel.
  exact (ap e (@hspace_right_identity _ HopfStage.sphere3_hspace x)
    @ (whiskerL (e x) (point_eq e) @ concat_p1 (e x))^).
Defined.
Local Definition left_unit (y:sphere) : difference (point sphere) y=1.
Proof.
  apply cancel.
  exact (ap e (@hspace_left_identity _ HopfStage.sphere3_hspace y)
    @ (whiskerR (point_eq e) (e y) @ concat_1p (e y))^).
Defined.

Local Definition row (x:sphere) : sphere ->* loops B := Build_pMap (difference x) (right_unit x).
Local Definition curried : sphere ->* (sphere ->** loops B) :=
  Build_pMap row (based_null (row (point sphere)) left_unit).

(** Applying the sphere-loop adjunction twice produces an actual sixfold
    loop. Its comparison theorem is stated before taking any truncation. *)
Local Definition coordinates : (sphere ->** (sphere ->** loops B)) <~>* iterated_loops 6 sphere :=
  pequiv_fmap_iterated_loops 6 e^-1* o*E
    pequiv_fmap_iterated_loops 3 (pmap_from_psphere_iterated_loops 3 (loops B)) o*E
    pmap_from_psphere_iterated_loops 3 (sphere ->** loops B).
Definition obstruction : iterated_loops 6 sphere := coordinates curried.
Definition agreement := forall x y:sphere, m x y = C.multiply e x y.

Local Definition based_paths {X Y:pType} (f:X <~>* Y) (x:X) :
  (x = point X) <~> (f x = point Y) :=
  equiv_concat_r (point_eq f) _ oE equiv_ap' f _ _.

Local Opaque coordinates.
Definition criterion : (obstruction = point (iterated_loops 6 sphere)) <-> agreement.
Proof.
  split.
  - intro h. pose (k:=(based_paths coordinates curried)^-1 h).
    intros x y. apply (equiv_inj e).
    refine (_ @ (C.preserves e x y)^).
    apply moveL_M1. exact (ap (fun f:sphere ->* (sphere ->** loops B)=>f x y) k).
  - intro agree. apply (based_paths coordinates curried).
    apply based_null. intro x. apply based_null. intro y.
    exact (cancel (ap e (agree x y) @ C.preserves e x y)).
Defined.

Local Definition six_sphere_coordinates :=
  (pmap_from_psphere_iterated_loops 6 sphere)^-1*.
Definition difference_map : psphere 6 ->* sphere := six_sphere_coordinates obstruction.
Definition difference_map_criterion : (difference_map=pconst) <-> agreement.
Proof.
  pose (read:=based_paths six_sphere_coordinates obstruction).
  split.
  - intro h. exact (fst criterion (read^-1 h)).
  - intro h. exact (read (snd criterion h)).
Defined.

Definition difference_class : Pi 6 sphere := tr obstruction.
Definition class_criterion : (difference_class=point (Pi 6 sphere)) <-> merely agreement.
Proof.
  pose (read:=@equiv_path_Tr _ (-1) _ obstruction (point (iterated_loops 6 sphere))).
  split.
  - intro h. exact (Trunc_functor (-1) (fst criterion) (read^-1 h)).
  - intro h. exact (read (Trunc_functor (-1) (snd criterion) h)).
Defined.

Definition original_laws (vanishes:obstruction=point (iterated_loops 6 sphere)) :
  C.Laws sphere m.
Proof.
  pose (eq_ops:=path_forall _ _ (fun x=>path_forall _ _ (fst criterion vanishes x))).
  exact (transport (C.Laws sphere) eq_ops^ (C.pull_laws e)).
Defined.
End Comparison.
End QuaternionicMultiplicationComparison.
