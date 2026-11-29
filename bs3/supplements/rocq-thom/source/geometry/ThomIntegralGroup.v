(** Ordinary integral cohomology as a homotopy group, with its additive
    operation compared to pointwise addition on representatives. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Int
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z
  Homotopy.EMSpace Homotopy.HomotopyGroup Homotopy.HSpace.Core Homotopy.HSpace.Coherent.
Require Import ThomAdditive.

Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section IntegralCohomology.
  Context `{Univalence}.
  Local Notation ZK n := K(abgroup_Z,n).
  Definition free_integral_group (n : nat) (X : Type) : Group :=
    Pi 1 [X -> ZK (S n), fun _ => point (ZK (S n))].

  Definition free_coefficient_loops (n : nat) (X : Type) :
    loops [X -> ZK (S n), fun _ => point (ZK (S n))] <~> (X -> ZK n).
  Proof.
    exact (equiv_functor_forall_id (fun _ : X => (pequiv_loops_em_em abgroup_Z n)^-1%equiv)
      oE (@equiv_path_arrow _ X (ZK (S n)) (fun _ => point _) (fun _ => point _))^-1%equiv).
  Defined.

  Definition free_group_classes (n : nat) (X : Type) : free_integral_group n X <~> Tr 0 (X -> ZK n) :=
    Trunc_functor_equiv 0 (free_coefficient_loops n X).

  Definition coefficient_addition (n : nat) := @hspace_op _ (@ishspace_cohhspace _ (iscohhspace_em (G:=abgroup_Z) n)).
  Definition class_addition (n : nat) (X : Type) (a b : Tr 0 (X -> ZK n)) : Tr 0 (X -> ZK n).
  Proof.
    strip_truncations. exact (tr (fun x => coefficient_addition n (a x) (b x))).
  Defined.

  Definition free_group_classes_add (n : nat) (X : Type) (a b : free_integral_group n X)
    : free_group_classes n X (@sg_op (free_integral_group n X) _ a b)
    = class_addition n X (free_group_classes n X a) (free_group_classes n X b).
  Proof.
    strip_truncations.
    change (@tr 0 _ (free_coefficient_loops n X (a @ b)) =
      @tr 0 _ (fun x => coefficient_addition n (free_coefficient_loops n X a x) (free_coefficient_loops n X b x))).
    apply ap, path_forall; intro x.
    pose (v := pequiv_loops_em_em abgroup_Z n).
    change (v^-1 (ap10 (a @ b) x) = v^-1 (v (v^-1 (ap10 a x)) @ v (v^-1 (ap10 b x)))).
    apply ap. rewrite ap10_pp, !eisretr. reflexivity.
  Defined.

  Definition endomorphism_on_free_classes (n : nat) {X : Type} (c : ZK n ->* ZK n)
    : Tr 0 (X -> ZK n) -> Tr 0 (X -> ZK n) :=
    Trunc_functor 0 (fun f : X -> ZK n => (fun x => c (f x)) : X -> ZK n).

  Definition homomorphism_on_models {G L : Group} {A B : Type} (g : G <~> A) (h : L <~> B)
    (m : A -> A -> A) (n : B -> B -> B)
    (gm : forall x y, g (@sg_op G _ x y) = m (g x) (g y))
    (hn : forall x y, h (@sg_op L _ x y) = n (h x) (h y))
    (f : A -> B) (fm : forall a b, f (m a b) = n (f a) (f b)) : GroupHomomorphism G L.
  Proof.
    refine (@Build_GroupHomomorphism G L (fun x : G => h^-1 (f (g x))) _).
    intros x y. apply (equiv_inj h). rewrite eisretr, gm, hn, !eisretr. apply fm.
    Unshelve. all: exact _.
  Defined.

  Definition cyclic_power_coordinate {G : Group} (d : GroupIsomorphism G abgroup_Z) (x : G) (m : Int)
    : d (grp_pow x m) = (m * d x)%int :=
    grp_pow_natural d m x @ abgroup_Z_ab_mul m (d x).

  Definition universal_cyclic_generator {G : Group} (d : GroupIsomorphism G abgroup_Z)
    (x : G) (f : GroupHomomorphism G G) (fx : d (f x) = 1%int) : IsEquiv (grp_pow x).
  Proof.
    pose (u := grp_iso_inverse d 1%int).
    assert (basis : forall a : G, grp_pow u (d a) = a).
    { intro a. apply (equiv_inj d).
      rewrite cyclic_power_coordinate. unfold u. rewrite eisretr. apply int_mul_1_r. }
    assert (unit : (d x * d (f u))%int = 1%int).
    { refine ((cyclic_power_coordinate d (f u) (d x))^ @ _).
      exact (ap d ((grp_pow_natural f (d x) u)^ @ ap f (basis x)) @ fx). }
    refine (isequiv_adjointify (grp_pow x) (fun a => (d a * d (f u))%int) _ _).
    - intro a. apply (equiv_inj d). rewrite cyclic_power_coordinate, <- int_mul_assoc.
      rewrite (int_mul_comm (d (f u)) (d x)), unit. apply int_mul_1_r.
    - intro z. rewrite cyclic_power_coordinate, <- int_mul_assoc, unit. apply int_mul_1_r.
  Defined.

  Definition group_isomorphism_on_models {G L : Group} {A B : Type} (g : G <~> A) (h : L <~> B)
    (m : A -> A -> A) (n : B -> B -> B)
    (gm : forall x y, g (@sg_op G _ x y) = m (g x) (g y))
    (hn : forall x y, h (@sg_op L _ x y) = n (h x) (h y))
    (f : A <~> B) (fm : forall a b, f (m a b) = n (f a) (f b)) : GroupIsomorphism G L :=
    Build_GroupIsomorphism _ _ (homomorphism_on_models g h m n gm hn f fm)
      (equiv_isequiv (h^-1%equiv oE f oE g)).

  Definition group_isomorphism_takes_generator {G L : Group} (f : GroupIsomorphism G L)
    (x : G) (generates : IsEquiv (grp_pow x)) : IsEquiv (grp_pow (f x)) :=
    isequiv_homotopic (Build_Equiv _ _ f (@isequiv_group_iso G L f) oE Build_Equiv _ _ (grp_pow x) generates)
      (fun z => grp_pow_natural f z x).

  Definition endomorphism_on_free_group (i : nat) (X : Type) (c : ZK (S (S i)) ->* ZK (S (S i)))
    : GroupHomomorphism (free_integral_group (S (S i)) X) (free_integral_group (S (S i)) X).
  Proof.
    refine (homomorphism_on_models (free_group_classes (S (S i)) X) (free_group_classes (S (S i)) X)
      (class_addition _ X) (class_addition _ X) (free_group_classes_add _ X) (free_group_classes_add _ X)
      (endomorphism_on_free_classes (S (S i)) c) _).
    intros a b. strip_truncations.
    change (@tr 0 _ (fun x => c (coefficient_addition _ (a x) (b x))) =
      tr (fun x => coefficient_addition _ (c (a x)) (c (b x)))).
    apply ap, path_forall; intro s.
    exact (rigid_map_additive i (isconnected_em (G:=abgroup_Z) (S i))
      (is0connected_em (G:=abgroup_Z) (S i)) _ (iscohhspace_em _) (iscohhspace_em _) c (a s) (b s)).
  Defined.

  Definition cyclic_orbit_generator {G : Group} {M D : Type} (d : GroupIsomorphism G abgroup_Z)
    (w : G <~> M) (z : M) (orbit : D <~> M) (act : D -> GroupHomomorphism G G)
    (compute : forall c, w (act c (w^-1 z)) = orbit c) : IsEquiv (grp_pow (w^-1 z)).
  Proof.
    pose (h := grp_iso_inverse d 1%int).
    pose (c := orbit^-1 (w h)).
    assert (p : act c (w^-1 z) = h).
    { exact (equiv_inj w (compute c @ eisretr orbit _)). }
    exact (universal_cyclic_generator d _ (act c) (ap d p @ eisretr d 1%int)).
  Defined.

  Definition fundamental_generates_free_group (i : nat) (X : Type) (e : X -> ZK (S (S i)))
    (d : GroupIsomorphism (free_integral_group (S (S i)) X) abgroup_Z)
    (h : IsEquiv (fun c : ZK (S (S i)) ->* ZK (S (S i)) => @tr 0 (X -> _) (fun x => c (e x))))
    : IsEquiv (grp_pow ((free_group_classes (S (S i)) X)^-1 (@tr 0 _ e))).
  Proof.
    pose (w := free_group_classes (S (S i)) X).
    refine (cyclic_orbit_generator d w (tr e) (Build_Equiv _ _ _ h) (endomorphism_on_free_group i X) _).
    intro c. exact (eisretr w _ @ ap (endomorphism_on_free_classes _ c) (eisretr w (tr e))).
  Defined.
End IntegralCohomology.
