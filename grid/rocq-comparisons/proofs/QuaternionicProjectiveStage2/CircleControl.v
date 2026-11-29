(** A closed nontrivial control for the general second-stage theorem.

    The standard library's associative circle multiplication supplies all
    inputs.  Thus this file constructs an actual S^1-family over its
    Hopf cofiber, with total space S^5.  It uses no associativity
    hypothesis supplied by a client.  It does not identify this circle
    multiplication with the finite-carrier complex multiplication. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres
  Homotopy.HSpace.Core Homotopy.HSpaceS1.
From QuaternionicProjectiveStage2 Require Import SphericalStage2.
Unset Allow StrictProp.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Open Scope trunc_scope.

Section CircleControl.
  Context `{Univalence}.
  Local Instance circle_connected : IsConnected 0 (psphere 1)
    := isconnected_sn (-1).

  Definition circle_left_translations (x : psphere 1)
    : IsEquiv (sgop_s1 x) := isequiv_hspace_left_op x.

  Definition circle_right_translations (y : psphere 1)
    : IsEquiv (fun x => sgop_s1 x y) := isequiv_hspace_right_op y.

  Definition circle_projective2 : Type
    := sphere_second_projective_base 1 hspace_s1
       circle_left_translations circle_right_translations.

  Definition circle_projective2_family : circle_projective2 -> Type
    := sphere_second_projective_family 1 hspace_s1
       circle_left_translations circle_right_translations
       associative_sgop_s1.

  Definition equiv_circle_projective2_total_sphere5
    : sig circle_projective2_family <~> Sphere 5
    := equiv_sphere_second_projective_total 1 hspace_s1
       circle_left_translations circle_right_translations
       associative_sgop_s1.
End CircleControl.

Check @equiv_circle_projective2_total_sphere5.
Print Assumptions equiv_circle_projective2_total_sphere5.
