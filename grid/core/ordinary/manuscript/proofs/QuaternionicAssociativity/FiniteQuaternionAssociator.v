(** The quaternionic multiplication of the accepted finite carrier, after
    its unit normalization and pointed transfer. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres
  Homotopy.HSpace.Core Classes.interfaces.canonical_names.
Require Import SyntheticHopf.Algebra.FiniteAlgebra SyntheticHopf.Spheres.Hopf.
Require Import QuaternionicAssociativity.FiniteQuaternionCoefficient QuaternionicAssociativity.FiniteQuaternionEightType.
Require Import QuaternionicAssociativity.NormalizedRawAssociativity.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope trunc_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Opaque sphere_hspace finite_multiplication isequiv_finite_left_translation isequiv_finite_right_translation.

Section Actual.
  Context `{Univalence}.
  Local Notation Q := (psphere@{Set} 3).
  Local Notation M := (sphere_hspace QuaternionAlgebra).
  Local Notation m := (@hspace_op Q M).

  Definition public_quaternion_product (x y : Q)
    : m x y = sphere_multiplication QuaternionAlgebra x y := idpath.

  Definition finite_quaternion_associator :=
    forall x y z : Q, m x (m y z) = m (m x y) z.

  Definition finite_quaternion_ninth_defect : iterated_loops 9 Q :=
    quaternionic_associator_defect M.

  Definition finite_quaternion_null_of_associator :=
    quaternionic_defect_null_of_associator M.

  Definition finite_quaternion_associator_of_null :=
    quaternionic_associator_of_defect_null M.

  Definition finite_quaternion_associator_through_eight :=
    eight_type_associative M.

  Definition finite_quaternion_truncated_associator :=
    eight_type_associative_on_generators M.
End Actual.

Section Raw.
  Context `{Univalence}.
  Local Transparent sphere_hspace.
  Definition finite_quaternion_associator_of_raw
    (h : Associative (finite_multiplication QuaternionAlgebra)) :
    Associative (sphere_multiplication QuaternionAlgebra).
  Proof.
    exact (spherical_associator_from_raw 3 (finite_multiplication QuaternionAlgebra)
      (isequiv_finite_left_translation QuaternionAlgebra) (isequiv_finite_right_translation QuaternionAlgebra) h).
  Defined.
End Raw.

Check @finite_quaternion_null_of_associator.
Check @finite_quaternion_associator_of_null.
Check @finite_quaternion_truncated_associator.
Print Assumptions finite_quaternion_null_of_associator.
Print Assumptions finite_quaternion_associator_of_null.
Print Assumptions finite_quaternion_truncated_associator.
Print Assumptions finite_quaternion_associator_of_raw.
