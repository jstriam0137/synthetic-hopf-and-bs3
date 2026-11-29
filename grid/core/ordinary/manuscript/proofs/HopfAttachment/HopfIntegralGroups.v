(** The additive groups via a delooping of the representing spectrum. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Spaces.Int
  Colimits.Pushout Homotopy.Suspension Homotopy.HomotopyGroup Homotopy.EMSpace
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
From HoTT.WildCat Require Import Core Equiv.
Require Import SyntheticHopf.Spheres.Hopf.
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

  Definition based_restriction (Y : pType) (t : IsTrunc 14 Y) :
    (based_attachment ->** Y) <~>* (psphere@{Set} 8 ->** Y) :=
    Build_pEquiv' (pointed_bottom_restriction Y t) idpath.
  Definition lower_integral_group : GroupIsomorphism
    (reduced_integral_group 8 based_attachment) abgroup_Z :=
    grp_iso_compose (sphere_integral_group 8)
      (groupiso_pi_functor 0 (based_restriction K(abgroup_Z,9) _)).

  Definition flat_filling (A : Type) (Y : pType) :
    {h : Unit -> Y & forall a : A, h tt = point Y} :=
    (fun _ => point Y; fun _ => idpath).

  Definition cone_maps_constant {A : Type} {B : pType} (f : A -> B) (Y : pType) :
    based_cone_maps f Y pconst = (@pconst B Y; flat_filling A Y).
  Proof.
    apply (ap (fun l : forall a : A, point Y = point Y =>
      (@pconst B Y; (fun _ : Unit => point Y; l)) : {g : B ->* Y & cone_fillings f g})).
    apply path_forall; intro a; apply ap_const.
  Defined.

  Definition based_cone_truncations (n : trunc_index) {A : Type} {B : pType}
    (f : A -> B) (Y : pType) (c : IsConnected (Tr (trunc_S n)) (B ->* Y)) :
    pTr n ([Pushout (const_tt A) f, pushr (point B)] ->** Y)
    <~>* [Tr n {h : Unit -> Y & forall a : A, h tt = point Y}, tr (flat_filling A Y)].
  Proof.
    refine (Build_pEquiv' (cone_truncations n f Y c) _).
    refine (ap (connected_fiber_truncations n c (@pconst B Y) (cone_fillings f))^-1
      (ap tr (cone_maps_constant f Y)) @ _).
    exact (eissect (connected_fiber_truncations n c (@pconst B Y) (cone_fillings f))
      (tr (flat_filling A Y))).
  Defined.

  Definition top_mapping_truncation (Y : pType)
    (c : IsConnected (Tr 2) (psphere@{Set} 8 ->* Y)) :
    pTr 1 (based_attachment ->** Y) <~>* pTr 1 (psphere@{Set} 16 ->** Y).
  Proof.
    pose (flip := (Build_pEquiv' (equiv_susp_neg (Sphere@{Set} 15)) idpath :
      [Susp (Sphere@{Set} 15), North] <~>* [Susp (Sphere@{Set} 15), South])).
    refine (pequiv_ptr_functor 1 (pequiv_pequiv_precompose (C:=Y) flip) o*E _).
    refine ((@based_cone_truncations 1 (Sphere@{Set} 15) pUnit (const_tt _) Y _)^-1* o*E _).
    exact (@based_cone_truncations 1 (Sphere@{Set} 15) (psphere@{Set} 8)
      octonionic_projection Y c).
  Defined.

  Definition high_bottom_connected_two :
    IsConnected (Tr 2) (psphere@{Set} 8 ->* K(abgroup_Z,17)) :=
    connected_sphere_maps 8 2 K(abgroup_Z,17)
      (@isconnected_pred_add 4 2 _ (connected_iterated_loops 8 8 K(abgroup_Z,17)
        (isconnected_em (G:=abgroup_Z) 16))).

  Definition upper_integral_group : GroupIsomorphism
    (reduced_integral_group 16 based_attachment) abgroup_Z :=
    grp_iso_compose (sphere_integral_group 16)
      (grp_iso_compose (grp_iso_inverse (grp_iso_pi_Tr 0 (psphere@{Set} 16 ->** K(abgroup_Z,17))))
        (grp_iso_compose (groupiso_pi_functor 0
          (top_mapping_truncation K(abgroup_Z,17) high_bottom_connected_two))
          (grp_iso_pi_Tr 0 (based_attachment ->** K(abgroup_Z,17))))).

  Definition integer_basis {G : Group} (e : GroupIsomorphism G abgroup_Z) : G :=
    grp_iso_inverse e 1%int.
  Definition basis_multiple {G : Group} (e : GroupIsomorphism G abgroup_Z) (n : Int) :
    grp_pow (integer_basis e) n = grp_iso_inverse e n.
  Proof.
    refine ((grp_pow_natural (grp_iso_inverse e) n 1%int)^ @ _).
    exact (ap (grp_iso_inverse e) (abgroup_Z_ab_mul n 1%int @ int_mul_1_r n)).
  Defined.
  Definition basis_generates {G : Group} (e : GroupIsomorphism G abgroup_Z) :
    IsEquiv (grp_pow (integer_basis e)) :=
    isequiv_homotopic (grp_iso_inverse e) (fun n => (basis_multiple e n)^).

  Definition degree8_generator := integer_basis lower_integral_group.
  Definition degree16_generator := integer_basis upper_integral_group.
  Definition degree8_generates : IsEquiv (grp_pow degree8_generator) :=
    basis_generates lower_integral_group.
  Definition degree16_generates : IsEquiv (grp_pow degree16_generator) :=
    basis_generates upper_integral_group.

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

  Definition degree8 : GroupIsomorphism (integral_group 8 based_attachment) abgroup_Z :=
    grp_iso_compose lower_integral_group
      (grp_iso_inverse (forget_basepoint_group 8 based_attachment
        (@isconnected_pred_add 4 2 _ (isconnected_em (G:=abgroup_Z) 8)))).
  Definition degree16 : GroupIsomorphism (integral_group 16 based_attachment) abgroup_Z :=
    grp_iso_compose upper_integral_group
      (grp_iso_inverse (forget_basepoint_group 16 based_attachment
        (@isconnected_pred_add 12 2 _ (isconnected_em (G:=abgroup_Z) 16)))).

  Definition u : integral_group 8 based_attachment := integer_basis degree8.
  Definition v : integral_group 16 based_attachment := integer_basis degree16.
  Definition u_generates : IsEquiv (grp_pow u) := basis_generates degree8.
  Definition v_generates : IsEquiv (grp_pow v) := basis_generates degree16.
End IntegralGroups.
