(** Integral cohomology of the BS3 Hopf attachments and their critical
    suspension classes, in the low-universe sphere coordinates of BS3Charts. *)
From HoTT Require Import Basics Types Pointed Truncations Spaces.Spheres
  Homotopy.EMSpace Algebra.AbGroups.Z.
From HopfResearch Require Import FiniteThom FiniteGenerators ThomLower
  ProjectionClasses BrunerieTheorem SuspensionKernel.
From BS3Research Require Import BS3Charts.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Section Applications.
  Context `{Univalence}.
  Local Notation q := quaternionic_small.
  Local Notation pOct := octonionic_small.
  Local Notation cq := (@isconnected_pred_add 0 1 _ (isconnected_sn 2)).
  Local Notation co := (@isconnected_pred_add 4 1 _ (isconnected_sn 6)).
  Local Notation eqc := (@isconnected_pred_add 0 1 _ (isconnected_em 3)).
  Local Notation eoc := (@isconnected_pred_add 4 1 _ (isconnected_em 7)).
  Local Notation tq := (@isconnected_pred_add 0 4 _ (isconnected_sn 5)).
  Local Notation toct := (@isconnected_pred_add 4 8 _ (isconnected_sn 13)).

  Definition quaternionic_thom_class :=
    thom_class_map 2 (psphere 4) q quaternionic_spherical quaternionic_north cq.
  Definition octonionic_thom_class :=
    thom_class_map 6 (psphere 8) pOct octonionic_spherical octonionic_north co.
  Definition quaternionic_thom_square :=
    integral_square 2 (psphere 4) q quaternionic_spherical quaternionic_north cq.
  Definition octonionic_thom_square :=
    integral_square 6 (psphere 8) pOct octonionic_spherical octonionic_north co.
  Definition quaternionic_thom_generates :=
    lower_thom_group_generates 2 q quaternionic_spherical quaternionic_north cq eqc tq
      (@isconnected_pred_add 0 2 _ (isconnected_em 4)).
  Definition octonionic_thom_generates :=
    lower_thom_group_generates 6 pOct octonionic_spherical octonionic_north co eoc toct
      (@isconnected_pred_add 4 2 _ (isconnected_em 8)).
  Definition quaternionic_square_generates :=
    square_group_generates 2 q quaternionic_spherical quaternionic_north cq eqc tq
      (@isconnected_pred_add 4 1 _ (isconnected_em 7))
      (@isconnected_pred_add 0 2 _ (isconnected_em 4)).
  Definition octonionic_square_generates :=
    square_group_generates 6 pOct octonionic_spherical octonionic_north co eoc toct
      (@isconnected_pred_add 12 1 _ (isconnected_em 15))
      (@isconnected_pred_add 4 2 _ (isconnected_em 8)).

  Definition quaternionic_class := projection_class 6 (psphere 4) cq q.
  Definition octonionic_class := projection_class 14 (psphere 8) co pOct.
  Definition quaternionic_kernel :
    (critical_suspension 2 quaternionic_class = point _) <~> whitehead_multiples 2 quaternionic_class :=
    brunerie_suspension_kernel 2 quaternionic_class.
  Definition octonionic_kernel :
    (critical_suspension 6 octonionic_class = point _) <~> whitehead_multiples 6 octonionic_class :=
    brunerie_suspension_kernel 6 octonionic_class.
End Applications.

Print Assumptions quaternionic_thom_square.
Print Assumptions octonionic_thom_square.
Print Assumptions quaternionic_thom_generates.
Print Assumptions octonionic_thom_generates.
Print Assumptions quaternionic_square_generates.
Print Assumptions octonionic_square_generates.
Print Assumptions quaternionic_kernel.
Print Assumptions octonionic_kernel.
