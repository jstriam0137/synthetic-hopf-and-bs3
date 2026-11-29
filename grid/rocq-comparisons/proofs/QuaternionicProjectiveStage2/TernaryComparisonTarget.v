(** The remaining geometric comparison, with concrete endpoints.

    [QuaternionicTernaryComparison] is an OPEN INPUT: no inhabitant of
    this record is supplied.  The direct ternary map is constructed in
    TernaryReader, and the binary product is exactly the accepted finite
    product.  Filling both comparison fields would finish the requested
    S^11-total-space family, through already proved theorems. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Spheres.Hopf.
From QuaternionicAssociativity Require Import FiniteQuaternionAssociator.
From QuaternionicProjectiveStage2 Require Import TernaryReader QuaternionicStage2 Stage2Defect.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Local Opaque sphere_hspace finite_multiplication isequiv_finite_left_translation
  isequiv_finite_right_translation.

Section ComparisonTarget.
  Context `{Univalence}.
  Local Notation Q := (Sphere@{Set} 3).
  Local Notation mul := (finite_multiplication QuaternionAlgebra).
  Local Definition ternary : Q -> Q -> Q -> Q
    := direct_quaternionic_ternary_product.

  Record QuaternionicTernaryComparison := {
    compare_left_bracketing : forall x y z : Q,
      mul (mul x y) z = ternary x y z;
    compare_right_bracketing : forall x y z : Q,
      mul x (mul y z) = ternary x y z
  }.

  Definition raw_associator_of_ternary_comparison
    (comparison : QuaternionicTernaryComparison)
    : forall x y z : Q, mul x (mul y z) = mul (mul x y) z
    := fun x y z => compare_right_bracketing comparison x y z
      @ (compare_left_bracketing comparison x y z)^.

  Definition normalized_associator_of_ternary_comparison
    (comparison : QuaternionicTernaryComparison)
    : finite_quaternion_associator
    := finite_quaternion_associator_of_raw
       (raw_associator_of_ternary_comparison comparison).

  Definition ninth_defect_null_of_ternary_comparison
    (comparison : QuaternionicTernaryComparison)
    : stage2_quaternion_ninth_defect = idpath
    := stage2_defect_null_of_associator
       (normalized_associator_of_ternary_comparison comparison).

  Definition quaternionic_stage2_of_ternary_comparison
    (comparison : QuaternionicTernaryComparison) : QuaternionicStage2
    := quaternionic_stage2_of_associator
       (normalized_associator_of_ternary_comparison comparison).
End ComparisonTarget.

Check @quaternionic_stage2_of_ternary_comparison.
Print Assumptions quaternionic_stage2_of_ternary_comparison.
