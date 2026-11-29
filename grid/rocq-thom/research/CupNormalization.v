(** The sphere normalization uniquely determines the integral coefficient pairing. *)
From HoTT Require Import Basics Types Pointed Spaces.Nat.Core Spaces.Spheres
   Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z Homotopy.EMSpace.
From HopfResearch Require Import IntegralCup.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope nat_scope.
Section Uniqueness.
  Context `{Univalence} (k p : nat).
  Local Notation q := (S k).
  Local Notation K n := (EilenbergMacLane abgroup_Z n).
  Local Notation M := (K p ->** K (q+p)).
  Context (level : IsTrunc q (K p ->* K (q+p))).
  Definition normalized_cup_unique
    (candidate : K q ->* M)
    (normalized : candidate o* sphere_class k = swap (fibre_cup_coordinate q p)) :
    forall x : K p, swap_value candidate x = integral_cup k p level x.
  Proof.
    intro x. apply (ap (fun v : K q ->* M => swap_value v x)).
    apply (equiv_inj (sphere_class_restriction k M level)).
    exact (sphere_class_restriction_beta k M level candidate @ normalized @
      (eisretr (sphere_class_restriction k M level) (swap (fibre_cup_coordinate q p)))^).
  Defined.
End Uniqueness.
