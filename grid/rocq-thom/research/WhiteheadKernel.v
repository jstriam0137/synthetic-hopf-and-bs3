(** Applying critical excision to a spherical generator of the universal fibre. *)
From HoTT Require Import Basics Types Pointed Truncations HFiber
  Spaces.Spheres Spaces.Int Spaces.Nat.Core Algebra.Groups.Group Algebra.AbGroups.Z
  Homotopy.HomotopyGroup Homotopy.Wedge.
From HoTT.WildCat Require Import Core Equiv.
From HopfResearch Require Import JamesKernel SuspensionKernel SphereDegree.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Section Whitehead.
  Context `{Univalence} (k : nat).
  Local Notation r := ((k+k.+2)%nat).
  Local Notation n := (S r).
  Local Notation A := (psphere@{Set} k.+2).
  Local Notation P := (pPi@{Set _} n).
  Local Notation G := (Pi@{Set _} n A).
  Context (a : psphere@{Set} n ->* pfiber (wedge_incl A A))
    (onto : IsSurjection (fmap P a)).
  Definition critical_attaching_map := james_boundary k o* a.
  Definition critical_attaching_class : G :=
    (fmap (Pi@{Set _} n) critical_attaching_map :
        GroupHomomorphism (Pi n (psphere@{Set} n)) G) (sphere_generator r).
  Definition critical_multiple (x : G) : Type :=
    merely {z : Int & grp_pow critical_attaching_class z = x}.

  Definition suspension_kernel_to_multiples (x : G)
    (h : critical_suspension k x = point _) : critical_multiple x.
  Proof.
    refine (Trunc_rec _ (critical_kernel_boundary k x h)).
    intros [y p]. refine (Trunc_rec _ (@center _ (onto y))). intros [z q].
    refine (tr (sphere_degree r z; _)).
    refine ((grp_pow_natural (fmap (Pi n) critical_attaching_map) _ (sphere_generator r))^ @ _).
    refine (ap (fmap P critical_attaching_map) (sphere_degree_decomposition r z) @ _).
    exact (fmap_comp P a (james_boundary k) z @ ap (fmap P (james_boundary k)) q @ p).
  Defined.

  Definition multiples_to_suspension_kernel (x : G) (h : critical_multiple x) :
    critical_suspension k x = point _.
  Proof.
    refine (Trunc_rec _ h). intros [z eq].
    refine (ap (critical_suspension k) eq^ @ _).
    pose (y := grp_pow (sphere_generator r) z).
    refine (ap (critical_suspension k) _ @ critical_boundary_vanish k (fmap P a y)).
    refine ((grp_pow_natural (fmap (Pi n) critical_attaching_map) z (sphere_generator r))^ @ _).
    exact (fmap_comp P a (james_boundary k) y).
  Defined.
End Whitehead.
