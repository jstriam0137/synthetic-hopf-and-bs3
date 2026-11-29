(** External client for the integral cup squares and critical suspension. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres Algebra.AbGroups.Z.
From SyntheticHopf Require Import Spheres.Hopf.
Require Import ThomCup ThomIsomorphism ThomEuler.
From JamesStage Require Import JamesTwo JoinConnectivity.
From WhiteheadCell Require Import WhiteheadFiber WhiteheadSphere WhiteheadCommutator BrunerieConvention.
From HopfResearch Require Import FiniteThom FiniteGenerators ThomLower SphereDegree CellKernel CupNormalization
  ProjectionClasses BrunerieTheorem.
Unset Allow StrictProp.

Check @cofiber_thom_square.
Check @normalized_cup_unique.
Check @spherical_thom_action.
Check @integral_square.
Check @quaternionic_thom_class.
Check @quaternionic_thom_cup_square.
Check @octonionic_thom_class.
Check @octonionic_thom_cup_square.
Check @quaternionic_euler_degree_isomorphism.
Check @octonionic_euler_degree_isomorphism.
Check @quaternionic_thom_square_generates.
Check @octonionic_thom_square_generates.
Check @quaternionic_thom_class_generates.
Check @octonionic_thom_class_generates.
Check @james_critical_equiv.
Check @j2_sphere_pi.
Check @whitehead_join_beta.
Check @whitehead_commutator.
Check @signed_fold_word.
Check @brunerie_lift_boundary.
Check @attachment_kernel_to_multiple.
Check @multiple_to_attachment_kernel.
Check @brunerie_suspension_kernel.
Check @brunerie_suspension_surjective.
Check @quaternionic_projection_kernel.
Check @octonionic_projection_kernel.

Print quaternionic_thom_cup_square.
Print octonionic_thom_cup_square.
Print quaternionic_projection_class.
Print octonionic_projection_class.
Print Assumptions quaternionic_thom_cup_square.
Print Assumptions octonionic_thom_cup_square.
Print Assumptions quaternionic_euler_degree_isomorphism.
Print Assumptions octonionic_euler_degree_isomorphism.
Print Assumptions quaternionic_thom_square_generates.
Print Assumptions octonionic_thom_square_generates.
Print Assumptions quaternionic_thom_class_generates.
Print Assumptions octonionic_thom_class_generates.
Print Assumptions brunerie_suspension_kernel.
Print Assumptions brunerie_suspension_surjective.
Print Assumptions quaternionic_projection_kernel.
Print Assumptions octonionic_projection_kernel.
