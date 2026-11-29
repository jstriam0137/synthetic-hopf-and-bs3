(** The same normalized endpoint for all sphere dimensions.  These are
    generic consumers; a closed octonionic finite-carrier input is still
    required. The real control below checks the disconnected pipeline. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Homotopy.SphericalNormalization
  Homotopy.SphericalHopfData Homotopy.SphericalHopf Spheres.SignControl.
Unset Allow StrictProp.

Definition spherical_hopf_from_raw_translations `{Univalence}
  (n : nat) (m : Sphere n -> Sphere n -> Sphere n)
  (left : forall x, IsEquiv (m x)) (right : forall y, IsEquiv (fun x => m x y))
  : SphericalHopfData n :=
  spherical_hopf_from_translations n
    (spherical_normalized_hspace n m left right)
    (spherical_normalized_left n m left right)
    (spherical_normalized_right n m left right).

(** This is the already constructed sign control passed through the same
    pole exchange and normalization as future finite-carrier instances.
    It is not yet an identification of the real finite-carrier operation. *)
Definition normalized_real_hopf `{Univalence} : SphericalHopfData 0 :=
  spherical_hopf_from_raw_translations 0 real_product real_left_equiv real_right_equiv.

Definition normalized_real_projection `{Univalence} : Sphere 1 -> Sphere 1 :=
  spherical_projection normalized_real_hopf.

