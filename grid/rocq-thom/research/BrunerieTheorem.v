(** Brunerie's critical suspension theorem for every S^d, d >= 2. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber Spaces.Int Spaces.Spheres
  Spaces.Nat.Core Homotopy.Suspension Homotopy.HomotopyGroup Homotopy.Wedge
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT.WildCat Require Import Core Equiv.
From WhiteheadCell Require Import BrunerieConvention.
From HopfResearch Require Import SphereDegree SuspensionKernel JamesKernel WhiteheadKernel ProjectionClasses.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Section Brunerie.
  Context `{Univalence} (k : nat).
  Local Notation r := ((k+k.+2)%nat).
  Local Notation n := (S r).
  Local Notation A := (psphere@{Set} k.+2).
  Local Notation G := (Pi@{Set _} n A).
  Local Notation P := (pPi@{Set _} n).

  Definition whitehead_fiber_onto : IsSurjection (fmap P (brunerie_sphere_lift k)) :=
    @issurj_pi_connmap _ r _ _ (brunerie_sphere_lift k) (brunerie_lift_connected k).

  Definition whitehead_square_class : G :=
    (fmap (Pi@{Set _} n) (brunerie_sphere_square k) : GroupHomomorphism (Pi n (psphere@{Set} n)) G)
       (sphere_generator r).

  Definition whitehead_class_comparison :
    critical_attaching_class k (brunerie_sphere_lift k) = whitehead_square_class.
  Proof.
    exact (fmap2 P (brunerie_lift_boundary k) (sphere_generator r)).
  Defined.

  Definition whitehead_multiples (x : G) :=
    merely {z : Int & grp_pow whitehead_square_class z = x}.

  Definition brunerie_suspension_kernel (x : G) :
    (critical_suspension k x = point _) <~> whitehead_multiples x.
  Proof.
    refine (equiv_iff_hprop _ _).
    - intro v. refine (Trunc_rec _ (suspension_kernel_to_multiples k _ whitehead_fiber_onto x v)).
      intros [z h]. exact (tr (z; (ap (fun t : G => grp_pow t z) whitehead_class_comparison)^ @ h)).
    - intro v. apply (multiples_to_suspension_kernel k (brunerie_sphere_lift k) x).
      refine (Trunc_rec _ v). intros [z h].
      exact (tr (z; ap (fun t : G => grp_pow t z) whitehead_class_comparison @ h)).
  Defined.
  Definition brunerie_suspension_surjective := critical_suspension_surjective k.
End Brunerie.

Definition quaternionic_projection_kernel `{Univalence} :
  (quaternionic_projection_suspension = point _) <~> whitehead_multiples 2 quaternionic_projection_class :=
  brunerie_suspension_kernel 2 quaternionic_projection_class.
Definition octonionic_projection_kernel `{Univalence} :
  (octonionic_projection_suspension = point _) <~> whitehead_multiples 6 octonionic_projection_class :=
  brunerie_suspension_kernel 6 octonionic_projection_class.
