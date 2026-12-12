(** External client with explicit dimensions and markings. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Spaces.Nat.Core
  Homotopy.HomotopyGroup Algebra.Groups.Group Algebra.AbGroups.AbelianGroup.
From HoTT.Axioms Require Import Univalence.
From HopfResearch Require Import SuspensionKernel.
Require Import LowStems.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope pointed_scope.

Definition first_family (k : nat) :
  GroupIsomorphism cyclic_two (Pi ((k+1)+1).+2 (psphere (k+1).+2)) :=
  first_stem k.

Definition second_family (k : nat) :
  GroupIsomorphism cyclic_two (Pi ((k+2)+2).+2 (psphere (k+2).+2)) :=
  second_stem k.

(** Unfold the names of the marked elements before evaluating a suspension. *)
Local Strategy -100 [first_family second_family stable_eta stable_eta_square suspended_eta].

Definition first_mark (k : nat) :
  first_family k true = stabilize 1 k (critical_suspension 0 hopf_generator) :=
  first_stem_one k.

Definition second_mark (k : nat) :
  second_family k true = stabilize 2 k (critical_suspension 1 eta_square) :=
  second_stem_one k.

Definition low_four : GroupIsomorphism cyclic_two (Pi 4 (psphere 2)) := pi4_s2.
Definition low_five_two : GroupIsomorphism cyclic_two (Pi 5 (psphere 2)) := pi5_s2.
Definition low_five : GroupIsomorphism cyclic_two (Pi 5 (psphere 3)) := pi5_s3.
Definition low_six : GroupIsomorphism cyclic_two (Pi 6 (psphere 4)) := second_family 0.
Definition later_first : GroupIsomorphism cyclic_two (Pi 8 (psphere 7)) := first_family 4.
Definition later_second : GroupIsomorphism cyclic_two (Pi 9 (psphere 7)) := second_family 3.

Print Assumptions first_family.
Print Assumptions second_family.
Print Assumptions first_mark.
Print Assumptions second_mark.
Print Assumptions stable_eta_step.
Print Assumptions stable_eta_square_step.
Print Assumptions stable_eta_nonzero.
Print Assumptions stable_eta_square_nonzero.
Print Assumptions eta_square_nonzero.
Print Assumptions suspended_eta_map.
Print Assumptions eta_square_map.
Print Assumptions hopf_pi3_one.
Print Assumptions pi4_s2_one.
Print Assumptions pi4_s3_one.
Print Assumptions pi5_s2_one.
Print Assumptions pi5_s3_one.
Print Assumptions pi6_s4_one.
Print Assumptions suspension_four_iso.
Print Assumptions low_four.
Print Assumptions low_five_two.
Print Assumptions low_five.
Print Assumptions low_six.
Print Assumptions later_first.
Print Assumptions later_second.
