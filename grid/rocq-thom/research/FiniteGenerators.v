(** The Euler class of each published projection is the fundamental sphere
    map up to a pointed automorphism of the integral coefficient type. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations Colimits.Pushout
  Modalities.ReflectiveSubuniverse Modalities.Modality Spaces.Spheres Spaces.Int Spaces.Nat.Core
  Homotopy.Suspension Homotopy.EMSpace Homotopy.HomotopyGroup Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
From HoTT Require Import Homotopy.HSpace.Core Homotopy.HSpace.Coherent.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Spheres.Hopf.
Require Import HopfAttachment.HopfAttachment HopfAttachment.HopfIntegralGroups
  ThomCup ThomOrientation ThomIsomorphism ThomEuler ThomAdditive ThomIntegralGroup.
From HopfResearch Require Import IntegralCup FiniteThom SphereDegree.

Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section EulerClass.
  Context `{Univalence}.
  Local Notation ZK n := (EilenbergMacLane abgroup_Z n).


  Section Sphere.
    Context (i : nat).
    Local Notation d := (S (S i)).
    Local Notation B := (psphere@{Set} d).
    Context {A : Type@{Set}} (p : A -> B)
      (spherical : forall b, merely (hfiber p b <~> Sphere@{Set} (S i)))
      (chart : hfiber p (point B) <~> Sphere@{Set} (S i))
      (connected_base : IsConnected (Tr 1) B)
      (connected_coefficients : IsConnected (Tr 1) (ZK d))
      (connected_total : IsConnected (Tr d) A).

    Definition sphere_bundle_euler_automorphism :
      {c : ZK d <~>* ZK d & tr (n:=0) (fun b => c (sphere_class (S i) b))
        = tr (euler_class_map i B p spherical chart connected_base)}.
    Proof.
      apply universal_classes_differ_by_automorphism.
      - srapply (free_fundamental_class B _ connected_coefficients _ _ (sphere_class_universal (S i))).
        exact (istrunc_equiv_istrunc _ (standard_fibre_coordinates (S i))^-1%equiv).
      - exact (euler_generating (S i) B p spherical chart connected_base connected_coefficients
          (connected_attachment_bottom d p connected_total) (sphere_class (S i)) (sphere_class_universal (S i))).
    Defined.

    Local Notation e := (euler_class_map i B p spherical chart connected_base).
    Local Notation orient :=  (orient_from_standard (S i) B (hfiber p) spherical chart connected_base (sphere_class (S i))).
    Local Notation cup := (integral_cup (S i) d (cup_level d i)).

    Definition sphere_bundle_thom_additive (a b : B -> ZK d) :
      cofiber_cup_action p cup (fun z => @hspace_op _ (@ishspace_cohhspace _ (iscohhspace_em d))
        (a z) (b z)) (assemble_thom_representative p orient) =
      @hspace_op _ (@ishspace_cohhspace _ (pointed_function_add _ (iscohhspace_em (d+d)%nat) _))
        (cofiber_cup_action p cup a (assemble_thom_representative p orient))
        (cofiber_cup_action p cup b (assemble_thom_representative p orient)).
    Proof.
      apply (thom_preserves_addition i p (iscohhspace_em d) (iscohhspace_em (d+d)%nat)
        (isconnected_em (G:=abgroup_Z) (S i)) (is0connected_em (G:=abgroup_Z) (S i)) _).
      - exact (spherical_thom_local_equivalence (S i) cup (sphere_class (S i))
          B p spherical chart connected_base (isequiv_integral_cup_on_sphere (S i) d (cup_level d i))).
      - intro x. unfold thom_fibre_action.
        assert (zero : cup (point (ZK d)) = pconst).
        { apply path_pforall. apply swap_at_point. }
        rewrite zero. apply path_pforall. srapply Build_pHomotopy.
        + intros z; reflexivity.
        + cbn. rewrite ap_const. reflexivity.
    Defined.
    Definition sphere_bundle_euler_connected : IsConnMap (Tr d) e.
    Proof.
      destruct sphere_bundle_euler_automorphism as [c equal_class].
      refine (Trunc_rec (A:= (fun b => c (sphere_class (S i) b)) = e) _
        ((equiv_path_Tr _ _)^-1 equal_class)).
      intros q. rewrite <- q.
      exact (@conn_map_compose (Tr d) _ _ _ (sphere_class (S i)) c
        (sphere_class_connected (S i)) (@conn_map_isequiv (Tr d) _ _ c _)).
    Defined.

    Definition based_sphere_bundle_euler : B ->* ZK d.
    Proof.
      refine (Build_pMap e _).
      pose (form := orient_from_standard (S i) B (hfiber p) spherical chart connected_base
        (sphere_class (S i)) (point B)).
      exact ((ap form (merid (chart^-1 (point (psphere (S i))))))^ @ point_eq form).
    Defined.

    Definition sphere_bundle_euler_degree_isomorphism : GroupIsomorphism (Pi d B) abgroup_Z :=
      grp_iso_compose (grp_iso_inverse (equiv_g_pi_n_em abgroup_Z (S i)))
        (@grp_iso_pi_connmap _ (S i) B (ZK d) based_sphere_bundle_euler sphere_bundle_euler_connected).

    Definition euler_group_element : free_integral_group d B :=
      (free_group_classes d B)^-1 (tr e).

    Definition euler_group_generates (coefficient_delooping : IsConnected (Tr 2) (ZK (S d)))
      : IsEquiv (grp_pow euler_group_element).
    Proof.
      pose (coord := grp_iso_compose (sphere_integral_group d)
          (grp_iso_inverse (forget_basepoint_group d B coefficient_delooping))).
      exact (fundamental_generates_free_group i B e coord
        (euler_generating (S i) B p spherical chart connected_base connected_coefficients
          (connected_attachment_bottom d p connected_total) (sphere_class (S i)) (sphere_class_universal (S i)))).
    Defined.

    Context (top_coefficients : IsConnected (Tr 1) (ZK (d+d)%nat)).
    Local Notation T := (cone_pointed p).
    Definition thom_on_free_classes : Tr 0 (B -> ZK d) <~> Tr 0 (T -> ZK (d+d)%nat) :=
      forget_pointed_classes T _ top_coefficients oE integral_thom_map i B p spherical chart connected_base.

    Definition thom_group_isomorphism : GroupIsomorphism (free_integral_group d B) (free_integral_group (d+d)%nat T).
    Proof.
      refine (group_isomorphism_on_models (free_group_classes d B) (free_group_classes (d+d)%nat T)
        (class_addition _ B) (class_addition _ T) (free_group_classes_add _ B) (free_group_classes_add _ T)
        thom_on_free_classes _).
      intros a b. strip_truncations.
      exact (ap (fun f : T ->* ZK (d+d)%nat => @tr 0 _ (fun x => f x))
        (sphere_bundle_thom_additive a b)).
    Defined.

    Definition square_group_element : free_integral_group (d+d)%nat T :=
      (free_group_classes _ T)^-1 (@tr 0 _ (fun t => cup (thom_class_map i B p spherical chart connected_base t)
        (thom_class_map i B p spherical chart connected_base t))).

    Definition square_group_element_is_thom_euler : square_group_element = thom_group_isomorphism euler_group_element.
    Proof.
      unfold square_group_element, euler_group_element, thom_group_isomorphism,
        group_isomorphism_on_models, homomorphism_on_models. cbn beta.
      change ((free_group_classes _ T)^-1 (tr (fun t => cup (thom_class_map i B p spherical chart connected_base t)
        (thom_class_map i B p spherical chart connected_base t))) =
        (free_group_classes _ T)^-1 (thom_on_free_classes (free_group_classes _ B ((free_group_classes _ B)^-1 (tr e))))).
      rewrite eisretr. apply ap.
      exact (ap (forget_pointed_classes T _ top_coefficients)
        (integral_square i B p spherical chart connected_base)).
    Defined.

    Definition square_group_generates (coefficient_delooping : IsConnected (Tr 2) (ZK (S d)))
      : IsEquiv (grp_pow square_group_element).
    Proof.
      rewrite square_group_element_is_thom_euler. apply group_isomorphism_takes_generator.
      exact (euler_group_generates coefficient_delooping).
    Defined.
  End Sphere.

  Definition quaternionic_euler_automorphism :=
    sphere_bundle_euler_automorphism 2 quaternionic_projection
      (merely_spherical_hopf_fibers QuaternionAlgebra) (equiv_hopf_fiber_north QuaternionAlgebra)
      (@isconnected_pred_add 0 1 _ (isconnected_sn 2))
      (@isconnected_pred_add 0 1 _ (isconnected_em 3))
      (@isconnected_pred_add 0 4 _ (isconnected_sn 5)).

  Definition octonionic_euler_automorphism :=
    sphere_bundle_euler_automorphism 6 octonionic_projection
      (merely_spherical_hopf_fibers OctonionAlgebra) (equiv_hopf_fiber_north OctonionAlgebra)
      (@isconnected_pred_add 4 1 _ (isconnected_sn 6))
      (@isconnected_pred_add 4 1 _ (isconnected_em 7))
      (@isconnected_pred_add 4 8 _ (isconnected_sn 13)).

  Definition quaternionic_euler_degree_isomorphism :=
    sphere_bundle_euler_degree_isomorphism 2 quaternionic_projection
      (merely_spherical_hopf_fibers QuaternionAlgebra) (equiv_hopf_fiber_north QuaternionAlgebra)
      (@isconnected_pred_add 0 1 _ (isconnected_sn 2))
      (@isconnected_pred_add 0 1 _ (isconnected_em 3))
      (@isconnected_pred_add 0 4 _ (isconnected_sn 5)).

  Definition octonionic_euler_degree_isomorphism :=
    sphere_bundle_euler_degree_isomorphism 6 octonionic_projection
      (merely_spherical_hopf_fibers OctonionAlgebra) (equiv_hopf_fiber_north OctonionAlgebra)
      (@isconnected_pred_add 4 1 _ (isconnected_sn 6))
      (@isconnected_pred_add 4 1 _ (isconnected_em 7))
      (@isconnected_pred_add 4 8 _ (isconnected_sn 13)).

  Definition quaternionic_thom_square_generates :=
    square_group_generates 2 quaternionic_projection
      (merely_spherical_hopf_fibers QuaternionAlgebra) (equiv_hopf_fiber_north QuaternionAlgebra)
      (@isconnected_pred_add 0 1 _ (isconnected_sn 2))
      (@isconnected_pred_add 0 1 _ (isconnected_em 3))
      (@isconnected_pred_add 0 4 _ (isconnected_sn 5))
      (@isconnected_pred_add 4 1 _ (isconnected_em 7))
      (@isconnected_pred_add 0 2 _ (isconnected_em 4)).

  Definition octonionic_thom_square_generates :=
    square_group_generates 6 octonionic_projection
      (merely_spherical_hopf_fibers OctonionAlgebra) (equiv_hopf_fiber_north OctonionAlgebra)
      (@isconnected_pred_add 4 1 _ (isconnected_sn 6))
      (@isconnected_pred_add 4 1 _ (isconnected_em 7))
      (@isconnected_pred_add 4 8 _ (isconnected_sn 13))
      (@isconnected_pred_add 12 1 _ (isconnected_em 15))
      (@isconnected_pred_add 4 2 _ (isconnected_em 8)).
End EulerClass.
