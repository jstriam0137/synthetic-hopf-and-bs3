(** A null circle inside S^3 gives a trivial restricted clutching family.

    The explicit circle inclusion uses the left factor of S^1*S^1.  Its
    nullhomotopy is a join glue to the right-factor basepoint.  Therefore
    restricting ANY map S^3 -> Aut(S^3) along it has a trivial associated
    S^3-family over S^2.  No associativity is used.

    This file is generic in that map.  It does not claim that this chosen
    inclusion is the archive's finite complex-coordinate embedding. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres
  Homotopy.Join.Core Homotopy.Join.JoinSusp Homotopy.Suspension.
From RectangularCliffordTest Require Import GenericClutching.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Definition restricted_circle_sphere_chart
  : Join (Sphere@{Set} 1) (Sphere@{Set} 1) <~> Sphere@{Set} 3
  := equiv_join_sphere 2 2.

Definition restricted_circle_in_sphere3 (a : Sphere@{Set} 1) : Sphere@{Set} 3
  := restricted_circle_sphere_chart (joinl a).

Definition restricted_circle_center : Sphere@{Set} 3
  := restricted_circle_sphere_chart (joinr (point (psphere@{Set} 1))).

Definition restricted_circle_null (a : Sphere@{Set} 1)
  : restricted_circle_in_sphere3 a = restricted_circle_center
  := ap restricted_circle_sphere_chart (jglue a (point (psphere@{Set} 1))).

Section RestrictedModule.
  Context `{Univalence} (rotation : Sphere@{Set} 3 -> (Sphere@{Set} 3 <~> Sphere@{Set} 3)).

  Definition restricted_sphere_clutch (a : Sphere@{Set} 1) : Sphere@{Set} 3 <~> Sphere@{Set} 3
    := rotation (restricted_circle_in_sphere3 a).

  Definition restricted_sphere_clutch_null (a : Sphere@{Set} 1)
    : restricted_sphere_clutch a = rotation restricted_circle_center
    := ap rotation (restricted_circle_null a).

  Definition restricted_sphere_family : Sphere@{Set} 2 -> Type
    := clutching_family restricted_sphere_clutch.

  Definition equiv_restricted_sphere_total
    : sig restricted_sphere_family <~> (Sphere@{Set} 2 * Sphere@{Set} 3)
    := equiv_null_clutching_total restricted_sphere_clutch
      (rotation restricted_circle_center) restricted_sphere_clutch_null.

  Definition equiv_restricted_sphere_total_over_base (z : sig restricted_sphere_family)
    : fst (equiv_restricted_sphere_total z) = z.1
    := idpath.
End RestrictedModule.

Print Assumptions restricted_circle_null.
Print Assumptions equiv_restricted_sphere_total.
