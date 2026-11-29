(** Independent client for the separate manuscript companion to the four cases. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations Spaces.Spheres
  Spaces.Int Homotopy.HSpace.Core Homotopy.Suspension Homotopy.EMSpace
  Algebra.Groups.Group Algebra.AbGroups.AbelianGroup Algebra.AbGroups.Z.
Require Import SyntheticHopf.Algebra.FiniteAlgebra SyntheticHopf.Spheres.Hopf.
Require Import OctonionicIdentities.FlexibilityClient.
Require Import QuaternionicAssociativity.FiniteQuaternionAssociator QuaternionicAssociativity.FiniteQuaternionCoordinates QuaternionicAssociativity.FiniteQuaternionNestedBoxes.
Require Import ChartChange.ExactChartClient.
Require Import HopfAttachment.ProjectiveAttachmentClient.
Unset Allow StrictProp.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Section AtTheConstructedProjections.
  Context `{Univalence}.
  Local Notation q := (sphere_multiplication QuaternionAlgebra).
  Local Notation omul := (sphere_multiplication OctonionAlgebra).
  Definition octonion_flexible : forall x y : Sphere@{Set} 7, omul (omul x y) x = omul x (omul y x)
    := FlexibilityClient.flexible.
  Definition octonion_left_alternative : forall x y : Sphere@{Set} 7, omul (omul x x) y = omul x (omul x y)
    := FlexibilityClient.alt_left.
  Definition octonion_right_alternative : forall x y : Sphere@{Set} 7, omul (omul y x) x = omul y (omul x x)
    := FlexibilityClient.alt_right.
  Definition quaternion_associative_through_eight : forall x y z : Sphere@{Set} 3,
    tr (q x (q y z)) = tr (q (q x y) z) :> Tr 8 (Sphere@{Set} 3)
    := finite_quaternion_truncated_associator.
  Definition cofiber_degree0 := ProjectiveAttachmentClient.group0.
  Definition cofiber_positive_off := ProjectiveAttachmentClient.vanishes.
  Definition cofiber_degree8 := ProjectiveAttachmentClient.group8.
  Definition cofiber_degree16 := ProjectiveAttachmentClient.group16.
  Definition coordinate_unit_squares := octonionic_exact_unit_squares.
  Definition coordinate_composition := octonionic_exact_composition.
End AtTheConstructedProjections.

Check @FlexibilityClient.moufang_e_y_z.
Check @FlexibilityClient.moufang_x_e_z.
Check @FlexibilityClient.moufang_x_y_e.
Check @finite_quaternion_null_of_associator.
Check @finite_quaternion_associator_of_null.
Check @finite_quaternion_associator_of_raw.
Check @ternary_quaternion_cell_sign.
Check @outer_binary_rectangles_disjoint.
Check @ProjectiveAttachmentClient.quotient_by_bottom.
Check @ProjectiveAttachmentClient.all_multiples8.
Check @ProjectiveAttachmentClient.all_multiples16.
Check @octonionic_three_charts.
Print Assumptions octonion_flexible.
Print Assumptions octonion_left_alternative.
Print Assumptions octonion_right_alternative.
Print Assumptions quaternion_associative_through_eight.
Print Assumptions coordinate_unit_squares.
Print Assumptions coordinate_composition.
Print Assumptions octonionic_three_charts.
Print Assumptions cofiber_degree0.
Print Assumptions cofiber_positive_off.
Print Assumptions cofiber_degree8.
Print Assumptions cofiber_degree16.

