Unset Allow StrictProp.
(** A disconnected real control for the common translation-based assembly.
    This is not yet the real finite-carrier readback theorem. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Homotopy.HSpace.Core.
From SyntheticHopf Require Import Homotopy.SphericalHopfData.
From SyntheticHopf Require Import Homotopy.SphericalHopf.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Definition sign_product (x y : Bool) : Bool := if x then y else negb y.
Definition sign_left_equiv (x : Bool) : Bool <~> Bool :=
  match x with true => equiv_idmap Bool | false => equiv_negb end.
Definition sign_right_equiv (x : Bool) : Bool <~> Bool.
Proof.
  refine (Build_Equiv _ _ (fun y => sign_product y x) _).
  apply (isequiv_adjointify _ (fun y => sign_product y x));
    destruct x; intros []; reflexivity.
Defined.

Definition real_product (x y : Sphere 0) : Sphere 0 :=
  equiv_S0_Bool^-1 (sign_product (equiv_S0_Bool x) (equiv_S0_Bool y)).

Definition real_hspace : IsHSpace (psphere 0).
Proof.
  refine (Build_IsHSpace (psphere 0) real_product _ _).
  - intro x. exact (eissect equiv_S0_Bool x).
  - intro x. unfold real_product.
    refine (ap (equiv_S0_Bool^-1) _ @ eissect equiv_S0_Bool x).
    destruct (equiv_S0_Bool x); reflexivity.
Defined.

Definition real_left_equiv (x : Sphere 0) :
  IsEquiv (real_product x).
Proof.
  refine (@isequiv_homotopic _ _
    (equiv_S0_Bool^-1 oE sign_left_equiv (equiv_S0_Bool x) oE equiv_S0_Bool)
    _ (equiv_isequiv _) _).
  intro y. unfold real_product. destruct (equiv_S0_Bool x); reflexivity.
Defined.
Definition real_right_equiv (x : Sphere 0) :
  IsEquiv (fun y => real_product y x) :=
  equiv_isequiv (equiv_S0_Bool^-1 oE sign_right_equiv (equiv_S0_Bool x) oE equiv_S0_Bool).

Definition real_hopf `{Univalence} : SphericalHopfData 0 :=
  spherical_hopf_from_translations 0 real_hspace real_left_equiv real_right_equiv.
Definition real_projection `{Univalence} : Sphere 1 -> Sphere 1 :=
  spherical_projection real_hopf.
Definition real_total `{Univalence} :
  { z : Sphere 1 & spherical_family real_hopf z } <~> Sphere 1 :=
  spherical_total real_hopf.

