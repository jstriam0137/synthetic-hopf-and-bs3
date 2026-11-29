From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import Cofiber EMSpace.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Spaces Require Import Spheres.
From HoTT.Spaces.Nat Require Import Core.
From HoTT.Axioms Require Import Univalence.
Require ProjectivePlane SyntheticS3Delooping QuaternionicProjectiveSpace SphereUniverses.
Require TorusSource MaximalTorusOfBS3 QuaternionicCellQuotient.

Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Import SyntheticS3Delooping.SyntheticS3Delooping.
Import MaximalTorusOfBS3.MaximalTorusOfBS3.
Import QuaternionicProjectiveSpace.QuaternionicProjectiveSpace.
Import QuaternionicCellQuotient.QuaternionicCellQuotient.

(** The map has the standard Eilenberg–Mac Lane source. The last
    path specifies its fibre inclusion in the two-truncated sphere. *)
Definition torus_map : K(abgroup_Z, 2) ->* BS3 := maximal_torus.
Definition torus_fiber_equivalence : pfiber torus_map <~>* psphere 2 :=
  maximal_torus_fiber.
Definition marked_torus_fiber (z : pfiber torus_map)
  : tr (torus_fiber_equivalence z) = TorusSource.torus_source (pfib torus_map z)
  := torus_coordinate z.

(** At stage n the inclusion has source HP^n and target HP^(n+1).
    All three results use the published loop coordinate of the same BS³. *)
Local Opaque BS3 BS3_connected loop_BS3.
(** Change only the universe of the sphere using the pointed equivalence
    obtained by iterated suspension of the two-element comparison. *)
Local Notation quaternion_coordinate :=
  (SphereUniverses.SphereUniverses.in_base_universe loop_BS3).
Definition cell_quotient (n : nat)
  : [Cofiber (pointed_inclusion BS3 n), cf_apex (pointed_inclusion BS3 n)]
    <~>* psphere (4 + n*4)%nat
  := cell BS3 quaternion_coordinate n.

Definition classifier_base_fiber (n : nat)
  : hfiber (classifier BS3 n) (point BS3) <~> Sphere (3 + n*4)%nat
  := fiber_at_point BS3 quaternion_coordinate n.

Definition classifier_connectivity (n : nat)
  : IsConnMap (Tr (2 + n*4)%nat) (classifier BS3 n)
  := @classifier_connected BS3 quaternion_coordinate univalence_axiom BS3_connected n.

Definition projective_truncation (n : nat)
  : Tr (2 + n*4)%nat (HP BS3 n) <~> Tr (2 + n*4)%nat BS3
  := @truncation_equiv BS3 quaternion_coordinate univalence_axiom BS3_connected n.

Print Assumptions torus_map.
Print Assumptions torus_fiber_equivalence.
Print Assumptions marked_torus_fiber.
Print Assumptions cell_quotient.
Print Assumptions classifier_base_fiber.
Print Assumptions classifier_connectivity.
Print Assumptions projective_truncation.
