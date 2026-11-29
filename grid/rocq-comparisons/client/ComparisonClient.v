(** Independent types on the released sphere operations and the submitted
    rectangular bundle. The product equivalence commutes with its projection. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Homotopy.Suspension
  Homotopy.HSpace.Coherent Homotopy.HSpaceS1.
From SyntheticHopf Require Import Homotopy.SphericalHopfData Algebra.FiniteAlgebra
  Spheres.Hopf Spheres.SignControl.
From StandardHopf Require Import StandardLowHopf CliffordTwoBlock ComplexProjective.
From RectangularCliffordTest Require Import CircleModule RectangularClient.
From QuaternionicProjectiveStage2 Require Import Stage2Client.
Unset Allow StrictProp.
Local Open Scope path_scope.

Section Client.
  Context `{Univalence}.
  Definition finite_sign_projection : Hopf.real_projection = SignControl.real_projection
    := real_sign_projection.
  Definition finite_circle_projection
    : Hopf.complex_projection = spherical_projection standard_circle_hopf
    := complex_standard_projection.
  Definition finite_circle_coherent
    : Build_IsCohHSpace _ Hopf.complex_hspace (sphere_unit_coherence ComplexAlgebra) = iscohhspace_s1
    := complex_standard_coherent_hspace.
  Definition two_block_bundle_product
    : { e : clifford_244_total <~> (Sphere@{Set} 2 * Sphere@{Set} 3) &
        forall p : clifford_244_total, fst (e p) = clifford_244_projection p }
    := (clifford_244_product; clifford_244_product_over_base).
End Client.

Check @finite_sign_projection.
Check @finite_circle_projection.
Check @finite_circle_coherent.
Check @real_sign_coherent_hspace.
Check @real_loop_exchanges_signs.
Check @real_sign_hopf.
Check @complex_standard_hopf.
Check @standard_circle_family.
Check @circle_diagonal_right_translation.
Check @clifford_244_clutch_null.
Check @clifford_244_fiber_chart.
Check @two_block_bundle_product.
Check @checked_clifford_266_family.
Check @requested_target_of_associator.
Check @requested_target_of_ninth_defect_null.
Check @checked_circle_second_stage.
Check @finite_circle_second_family.
Check @finite_circle_second_bottom.
Check @finite_circle_second_cone.
Check @finite_circle_second_total.
Print Assumptions finite_sign_projection.
Print Assumptions finite_circle_projection.
Print Assumptions finite_circle_coherent.
Print Assumptions real_sign_coherent_hspace.
Print Assumptions real_loop_exchanges_signs.
Print Assumptions real_sign_hopf.
Print Assumptions complex_standard_hopf.
Print Assumptions standard_circle_family.
Print Assumptions circle_diagonal_right_translation.
Print Assumptions clifford_244_clutch_null.
Print Assumptions clifford_244_fiber_chart.
Print Assumptions two_block_bundle_product.
Print Assumptions checked_clifford_266_family.
Print Assumptions requested_target_of_associator.
Print Assumptions requested_target_of_ninth_defect_null.
Print Assumptions checked_circle_second_stage.
Print Assumptions finite_circle_second_total.
