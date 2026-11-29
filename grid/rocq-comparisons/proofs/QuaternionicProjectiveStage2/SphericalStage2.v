(** The second projective family of an associative sphere H-space.

    The associator is an explicit input.  The base is the cofiber of the
    actual Hopf projection constructed from the same multiplication and
    translation proofs.  The total space is S^(3n+2), with no truncation
    of the fibre, base, or total space. *)
From HoTT Require Import Basics Types Pointed HFiber Spaces.Spheres
  Spaces.Nat.Core Colimits.Pushout Homotopy.HSpace.Core
  Homotopy.Hopf Homotopy.Join.JoinSusp.
From SyntheticHopf Require Import Homotopy.SphericalHopf
  Homotopy.SphericalHopfData.
From QuaternionicProjectiveStage2 Require Import ProjectiveStep HopfPullback.
Unset Allow StrictProp.

Local Open Scope path_scope.
Local Open Scope pointed_scope.

Definition second_projective_total_dimension (n : nat) : trunc_index
  := ((S n + S n + S n)%nat).-1.

Section SphericalSecondStage.
  Context `{Univalence} (n : nat) (M : IsHSpace (psphere n)).
  Local Existing Instance M.
  Local Notation X := (psphere n).
  Local Notation mul := (@hspace_op X M).
  Context (left_translations : forall x, IsEquiv (mul x)).
  Context (right_translations : forall y, IsEquiv (fun x => mul x y)).
  Local Existing Instance left_translations.
  Local Existing Instance right_translations.

  Local Notation F := (hopf_construction X).
  Local Notation hopf_total :=
    (sphere_hopf_total n M left_translations right_translations).
  Local Notation hopf_map :=
    (sphere_hopf_projection n M left_translations right_translations).

  Definition sphere_second_projective_base : Type
    := Pushout (const_tt (Sphere (hopf_total_dimension n))) hopf_map.

  Definition sphere_second_projective_bottom
    : Sphere (S n) -> sphere_second_projective_base := pushr.

  Definition sphere_second_projective_cone : sphere_second_projective_base
    := pushl tt.

  Context (associator : forall x y z : X,
    mul x (mul y z) = mul (mul x y) z).

  Local Definition fibre_action :=
    hopf_fibre_action X M left_translations associator.
  Local Definition fibre_action_left :=
    isequiv_hopf_fibre_action_left X M left_translations associator.
  Local Definition fibre_action_right :=
    isequiv_hopf_fibre_action_right X M left_translations
      right_translations associator.

  Definition sphere_second_projective_family
    : sphere_second_projective_base -> Type
    := projective_presented_family F fibre_action fibre_action_left
       hopf_map hopf_total^-1%equiv (fun _ => idpath).

  Definition sphere_second_projective_family_bottom (b : Sphere (S n))
    : sphere_second_projective_family (sphere_second_projective_bottom b)
      = F b := idpath.

  Definition sphere_second_projective_family_cone
    : sphere_second_projective_family sphere_second_projective_cone
      = Sphere n := idpath.

  Definition equiv_sphere_second_projective_total
    : sig sphere_second_projective_family
      <~> Sphere (second_projective_total_dimension n).
  Proof.
    refine (equiv_join_sphere (S n + S n)%nat (S n) oE _).
    exact (projective_presented_total_join F fibre_action
      fibre_action_left fibre_action_right hopf_map
      hopf_total^-1%equiv (fun _ => idpath)).
  Defined.

  Definition sphere_second_projective_projection
    : Sphere (second_projective_total_dimension n)
      -> sphere_second_projective_base
    := pr1 o equiv_sphere_second_projective_total^-1.

  Definition sphere_second_projective_projection_total
    (u : sig sphere_second_projective_family)
    : sphere_second_projective_projection
        (equiv_sphere_second_projective_total u) = u.1
    := ap pr1 (eissect equiv_sphere_second_projective_total u).

  Definition equiv_sphere_second_projective_fiber
    (b : sphere_second_projective_base)
    : hfiber sphere_second_projective_projection b
      <~> sphere_second_projective_family b.
  Proof.
    refine ((hfiber_fibration b sphere_second_projective_family)^-1 oE _).
    exact (equiv_functor_hfiber
      (f := sphere_second_projective_projection) (g := pr1)
      (h := equiv_sphere_second_projective_total^-1%equiv)
      (k := equiv_idmap _) (fun _ => idpath) b).
  Defined.
End SphericalSecondStage.

Print Assumptions equiv_sphere_second_projective_total.
Print Assumptions sphere_second_projective_family_bottom.
Print Assumptions equiv_sphere_second_projective_fiber.
