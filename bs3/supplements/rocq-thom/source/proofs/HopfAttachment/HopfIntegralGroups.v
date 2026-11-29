(** The additive groups via a delooping of the representing spectrum. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Spaces.Int
  Colimits.Pushout Homotopy.Suspension Homotopy.HomotopyGroup Homotopy.EMSpace
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
From HoTT.WildCat Require Import Core Equiv.
Require Import HopfAttachment.HopfAttachment HopfAttachment.HopfIntegralClasses.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section IntegralGroups.
  Context `{Univalence}.
  Definition reduced_integral_group (n : nat) (X : pType) : Group :=
    Pi 1 (X ->** K(abgroup_Z, S n)).

  Definition group_class_equiv (n : nat) (X : pType) :
    reduced_integral_group n X <~> reduced_integral_classes n X.
  Proof.
    refine (Trunc_functor_equiv 0 _).
    exact ((pequiv_pequiv_postcompose (pequiv_loops_em_em abgroup_Z n)^-1*)
      o*E equiv_loops_ppforall (fun _ : X => K(abgroup_Z, S n))).
  Defined.

  Fixpoint sphere_shift (n : nat) :
    K(abgroup_Z,1) <~>* iterated_loops n K(abgroup_Z, S n) :=
    match n with
    | O => pequiv_pmap_idmap
    | S m => (unfold_iterated_loops' m K(abgroup_Z, S (S m)))^-1*
        o*E (emap (iterated_loops m) (pequiv_loops_em_em abgroup_Z (S m)))
        o*E sphere_shift m
    end.

  Definition sphere_integral_group (n : nat) :
    GroupIsomorphism (reduced_integral_group n (psphere@{Set} n)) abgroup_Z :=
    grp_iso_compose (grp_iso_inverse (equiv_g_pi_n_em abgroup_Z 0))
      (groupiso_pi_functor 0 ((sphere_shift n)^-1* o*E
        pmap_from_psphere_iterated_loops n K(abgroup_Z,S n))).

  Definition all_evaluations (X Y : pType) :
    {y : Y & {g : X -> Y & g (point X) = y}} <~> (X -> Y).
  Proof.
    srefine (equiv_adjointify (fun d => d.2.1) (fun g => (g (point X); (g; idpath))) _ _).
    - intro g; reflexivity.
    - intros [y [g p]]; destruct p; reflexivity.
  Defined.

  Definition pointed_to_free (n : trunc_index) (X Y : pType)
    (c : IsConnected (Tr (trunc_S n)) Y) :
    pTr n (X ->** Y) <~>* pTr n [X -> Y, fun _ => point Y].
  Proof.
    exact (Build_pEquiv' (Trunc_functor_equiv n (all_evaluations X Y) oE
      connected_fiber_truncations n c (point Y) (fun y => {g : X -> Y & g (point X) = y})
      oE Trunc_functor_equiv n (issig_pmap X Y)^-1%equiv) idpath).
  Defined.

  Definition integral_group (n : nat) (X : pType) : Group :=
    Pi 1 [X -> K(abgroup_Z, S n), fun _ => point K(abgroup_Z, S n)].

  Definition integral_class_equiv (n : nat) (X : pType) :
    integral_group n X <~> Tr 0 (X -> K(abgroup_Z,n)).
  Proof.
    refine (Trunc_functor_equiv 0 (_ oE (equiv_path_forall _ _)^-1%equiv)).
    exact (equiv_functor_forall_id (fun _ : X => (pequiv_loops_em_em abgroup_Z n)^-1%equiv)).
  Defined.

  Definition forget_basepoint_group (n : nat) (X : pType)
    (c : IsConnected (Tr 2) K(abgroup_Z, S n)) :
    GroupIsomorphism (reduced_integral_group n X) (integral_group n X) :=
    grp_iso_compose (grp_iso_inverse (grp_iso_pi_Tr 0 _))
      (grp_iso_compose (groupiso_pi_functor 0 (pointed_to_free 1 X _ c))
        (grp_iso_pi_Tr 0 _)).

End IntegralGroups.
