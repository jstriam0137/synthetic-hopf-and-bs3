Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
Require RotationTorsors OctahedralRelations.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** A loop that fixes an oriented coordinate pole can be lifted to the
    oriented marking cover. Killing all such loops kills the whole group,
    independently of which central extension occurs upstairs. *)
Section Descent.
Context `{fe:Funext} {G H K:Group} (q:GroupHomomorphism G H)
  (onto:forall h,merely (hfiber q h)) (f:GroupHomomorphism G K)
  (kernel:forall g,q g=mon_unit -> f g=mon_unit).
Local Definition same_fiber (a b:G) (p:q a=q b) : f a=f b.
Proof.
  assert (u:q(a*inv b)=mon_unit) by (rewrite grp_homo_op, grp_homo_inv, p; apply grp_inv_r).
  pose proof (kernel _ u) as e. rewrite grp_homo_op, grp_homo_inv in e.
  exact ((grp_inv_gV_g (f a) (f b))^ @ ap (fun k=>k*f b) e @ grp_unit_l (f b)).
Defined.
Local Definition value (h:H) := {z:K & forall g, q g=h -> f g=z}.
Local Instance unique_value (h:H) : IsHProp (value h).
Proof.
  apply hprop_allpath. intros [x a] [y b]. apply path_sigma_hprop.
  simple refine (Trunc_rec _ (onto h)). intros [g p]. exact ((a g p)^ @ b g p).
Defined.
Local Definition factor_value (h:H) : value h.
Proof.
  simple refine (Trunc_rec _ (onto h)). intros [g p]. exists (f g). intros a t.
  apply same_fiber. exact (t @ p^).
Defined.
Local Definition factor : GroupHomomorphism H K.
Proof.
  refine (@Build_GroupHomomorphism H K (fun h=>(factor_value h).1) _). intros a b.
  simple refine (Trunc_rec _ (onto a)). intros [x []].
  simple refine (Trunc_rec _ (onto b)). intros [y []].
  exact (((factor_value _).2 (x*y) (grp_homo_op q x y))^ @ grp_homo_op f x y
    @ ap011 (.*.) ((factor_value _).2 x 1) ((factor_value _).2 y 1)).
Defined.
Definition killing_lifts (a:H)
  (generates:forall (L:Group)(g:GroupHomomorphism H L), g a=mon_unit -> forall b,g b=mon_unit)
  (kill:forall x,q x=a -> f x=mon_unit) (x:G) : f x=mon_unit.
Proof.
  refine ((factor_value _).2 x 1 @ generates K factor _ (q x)).
  simple refine (Trunc_rec _ (onto a)). intros [t p]. exact (((factor_value a).2 t p)^ @ kill t p).
Defined.
End Descent.

Module RotationNormalGeneration.
Module R := RotationTorsors.RotationTorsors.
Module N := OctahedralRelations.OctahedralRelations.
Definition quarter := R.quotient BinaryOctahedral.BinaryOctahedral.a.
Definition quarter_normally_generates (L:Group)(f:GroupHomomorphism R.rotation_group L)
  (zero:f quarter=mon_unit) (r:R.rotation) : f r=mon_unit.
Proof.
  pose (g:=grp_homo_compose f R.quotient_hom).
  refine (_ @ N.quarter_turn_normally_generates g zero (R.lift r)).
  exact (ap f (R.quotient_section r)^).
Defined.
End RotationNormalGeneration.
