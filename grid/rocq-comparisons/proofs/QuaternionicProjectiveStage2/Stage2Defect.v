(** An explicitly instantiated associativity obstruction for the new stage.

    The archive's separate monomorphic defect and null-to-associator aliases
    carry independently instantiated auxiliary coefficient universes.  This
    module uses one fixed universe instance throughout: the sphere and all
    coefficient parameters lie in Set, while the required larger universe
    is the fresh [stage2_defect_upper].  Only the original generic theorems
    are specialized; no original source or global universe is changed.

    [stage2_quaternion_ninth_defect] is a NEW alias.  No equality with the
    archive's [finite_quaternion_ninth_defect] is asserted.  The two maps
    below establish the two implications between its specified nullhomotopy
    and an untruncated associator of the original normalized multiplication.
    Neither an associator nor a nullhomotopy is constructed here. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres
  Homotopy.HSpace.Core.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Spheres.Hopf.
From QuaternionicAssociativity Require Import FiniteQuaternionAssociator
  FiniteQuaternionCoefficient.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Opaque finite_multiplication isequiv_finite_left_translation
  isequiv_finite_right_translation sphere_hspace.
Local Opaque quaternionic_associator_defect quaternionic_top_coefficient
  sphere3_coefficient quaternionic_associator_of_defect_null
  quaternionic_defect_null_of_associator.

Universe stage2_defect_upper.
Constraint Set < stage2_defect_upper.
Section Stage2Defect.
Context `{Univalence}.
Local Notation Q := (psphere@{Set} 3).
Local Notation M := (sphere_hspace QuaternionAlgebra).
Definition stage2_quaternion_ninth_defect : iterated_loops 9 Q :=
  @quaternionic_associator_defect@{Set stage2_defect_upper
      Set Set Set Set Set Set Set Set Set Set
      Set Set Set Set Set Set Set Set Set Set
      Set Set Set Set Set Set Set Set Set Set
      Set Set Set Set Set Set Set Set Set Set
      Set Set Set Set Set Set Set Set Set Set
      Set Set Set Set Set Set Set Set Set Set} H M.
Definition stage2_associator_of_defect_null
  (null : stage2_quaternion_ninth_defect = idpath)
  : finite_quaternion_associator :=
  @quaternionic_associator_of_defect_null@{Set
      Set Set Set Set Set Set Set Set Set Set
      Set Set Set Set Set Set Set Set Set Set
      Set Set Set Set Set Set Set Set Set Set stage2_defect_upper} H M null.
Definition stage2_defect_null_of_associator
  (a : finite_quaternion_associator)
  : stage2_quaternion_ninth_defect = idpath :=
  @quaternionic_defect_null_of_associator@{Set stage2_defect_upper
      Set Set Set Set Set Set Set Set Set Set
      Set Set Set Set Set Set Set Set Set Set
      Set Set Set Set Set Set Set Set Set Set} H M a.
End Stage2Defect.
Print Assumptions stage2_associator_of_defect_null.
Print Assumptions stage2_defect_null_of_associator.
