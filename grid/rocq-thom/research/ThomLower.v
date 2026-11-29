(** The integral Thom class generates cohomology in the rank of each
    published spherical fibration. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations Colimits.Pushout
  Modalities.ReflectiveSubuniverse Spaces.Spheres Homotopy.EMSpace
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Spheres.Hopf.
Require Import HopfAttachment.HopfAttachment ThomCup ThomIntegralGroup.
From HopfResearch Require Import FiniteThom FiniteGenerators.

Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section LowerClass.
  Context `{Univalence}.
  Local Notation ZK n := K(abgroup_Z,n).

  Definition bottom_restriction_group (d : nat) {A B : Type} (p : A -> B)
    (high_bottom : IsConnMap (Tr d) (pushr' (const_tt A) p))
    : GroupIsomorphism (free_integral_group d (cone_pointed p)) (free_integral_group d B).
  Proof.
    pose (v := @equiv_o_conn_map (Tr d) _ _ _ _ high_bottom (fun _ => ZK d) (fun _ => istrunc_em)).
    refine (group_isomorphism_on_models (free_group_classes d (cone_pointed p)) (free_group_classes d B)
      (class_addition _ _) (class_addition _ _) (free_group_classes_add _ _) (free_group_classes_add _ _)
      (Trunc_functor_equiv 0 v) _).
    intros x y. strip_truncations; reflexivity.
  Defined.

  Section Sphere.
    Context (i : nat).
    Local Notation d := (S (S i)).
    Local Notation B := (psphere@{Set} d).
    Context {A : Type@{Set}} (p : A -> B)
      (spherical : forall b, merely (hfiber p b <~> Sphere@{Set} (S i)))
      (chart : hfiber p (point B) <~> Sphere@{Set} (S i))
      (connected_base : IsConnected (Tr 1) B)
      (connected_coefficients : IsConnected (Tr 1) (ZK d))
      (connected_total : IsConnected (Tr d) A)
      (coefficient_delooping : IsConnected (Tr 2) (ZK (S d))).
    Local Notation T := (cone_pointed p).
    Local Notation U := (thom_class_map i B p spherical chart connected_base).
    Definition lower_thom_group_element : free_integral_group d T :=
      (free_group_classes d T)^-1 (@tr 0 (T -> ZK d) (fun t => U t)).

    Definition lower_thom_group_generates : IsEquiv (grp_pow lower_thom_group_element).
    Proof.
      pose (R := bottom_restriction_group d p (connected_attachment_bottom d p connected_total)).
      pose (e := euler_group_element i p spherical chart connected_base).
      assert (beta : R lower_thom_group_element = e).
      { change ((free_group_classes d B)^-1 (Trunc_functor 0 (fun u : T -> ZK d => (u o pushr : B -> ZK d))
          (free_group_classes d T ((free_group_classes d T)^-1 (tr (fun t => U t))))) = e).
        rewrite eisretr. reflexivity. }
      assert (inv : lower_thom_group_element = grp_iso_inverse R e).
      { exact ((eissect R _)^ @ ap (grp_iso_inverse R) beta). }
      rewrite inv. apply group_isomorphism_takes_generator.
      exact (euler_group_generates i p spherical chart connected_base connected_coefficients
        connected_total coefficient_delooping).
    Defined.
  End Sphere.

  Definition quaternionic_thom_class_generates :=
    lower_thom_group_generates 2 quaternionic_projection
      (merely_spherical_hopf_fibers QuaternionAlgebra) (equiv_hopf_fiber_north QuaternionAlgebra)
      (@isconnected_pred_add 0 1 _ (isconnected_sn 2))
      (@isconnected_pred_add 0 1 _ (isconnected_em 3))
      (@isconnected_pred_add 0 4 _ (isconnected_sn 5))
      (@isconnected_pred_add 0 2 _ (isconnected_em 4)).

  Definition octonionic_thom_class_generates :=
    lower_thom_group_generates 6 octonionic_projection
      (merely_spherical_hopf_fibers OctonionAlgebra) (equiv_hopf_fiber_north OctonionAlgebra)
      (@isconnected_pred_add 4 1 _ (isconnected_sn 6))
      (@isconnected_pred_add 4 1 _ (isconnected_em 7))
      (@isconnected_pred_add 4 8 _ (isconnected_sn 13))
      (@isconnected_pred_add 4 2 _ (isconnected_em 8)).
End LowerClass.
