(** The finite circle operation is associative after transport of the
    standard operation. Its Hopf projection therefore has a next projective stage. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Homotopy.HSpace.Core
  Classes.interfaces.abstract_algebra Homotopy.HSpaceS1 Colimits.Pushout.
From SyntheticHopf Require Import Homotopy.SphericalNormalization Algebra.FiniteAlgebra Spheres.Hopf.
From QuaternionicProjectiveStage2 Require Import SphericalStage2.
From StandardHopf Require Import StandardLowHopf.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Local Opaque finite_multiplication isequiv_finite_left_translation isequiv_finite_right_translation.

Section ComplexStage.
  Context `{Univalence}.
  Local Notation C := (psphere@{Set} 1).
  Local Notation M := (sphere_hspace ComplexAlgebra).
  Definition finite_circle_associative : Associative (sphere_multiplication ComplexAlgebra)
    := transport (fun N : IsHSpace C => Associative (@hspace_op C N))
         complex_circle_hspace^ associative_sgop_s1.

  Local Notation l := (spherical_normalized_left 1 (finite_multiplication ComplexAlgebra)
    (isequiv_finite_left_translation ComplexAlgebra) (isequiv_finite_right_translation ComplexAlgebra)).
  Local Notation r := (spherical_normalized_right 1 (finite_multiplication ComplexAlgebra)
    (isequiv_finite_left_translation ComplexAlgebra) (isequiv_finite_right_translation ComplexAlgebra)).
  Definition finite_circle_second_family : Pushout (const_tt (Sphere@{Set} 3)) complex_projection -> Type
    := sphere_second_projective_family 1 M l r finite_circle_associative.
  Definition finite_circle_second_bottom (b : Sphere@{Set} 2)
    : finite_circle_second_family (pushr b) = hopf_family ComplexAlgebra b := idpath.
  Definition finite_circle_second_cone : finite_circle_second_family (pushl tt) = Sphere@{Set} 1 := idpath.
  Definition finite_circle_second_total : sig finite_circle_second_family <~> Sphere@{Set} 5
    := equiv_sphere_second_projective_total 1 M l r finite_circle_associative.
End ComplexStage.
