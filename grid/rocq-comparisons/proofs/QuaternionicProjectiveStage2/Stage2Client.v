(** An independent statement of the requested quaternionic target.
    The two sufficient hypotheses are displayed in the theorem types.
    Neither hypothesis is proved in this client. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Colimits.Pushout.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Spheres.Hopf.
From QuaternionicAssociativity Require Import FiniteQuaternionAssociator.
From QuaternionicProjectiveStage2 Require Import QuaternionicStage2 CircleControl Stage2Defect.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Open Scope type_scope.
Local Opaque sphere_hspace finite_multiplication isequiv_finite_left_translation
  isequiv_finite_right_translation.

Section Client.
  Context `{Univalence}.

  Definition RequestedQuaternionicSecondStage : Type :=
    { F : Pushout (const_tt (Sphere@{Set} 7)) quaternionic_projection -> Type &
      (forall b : Sphere@{Set} 4,
        F (pushr b) = hopf_family QuaternionAlgebra b) *
      ((F (pushl tt) = Sphere@{Set} 3) *
       (sig F <~> Sphere@{Set} 11)) }.

  Definition requested_target_of_stage (stage : QuaternionicStage2)
    : RequestedQuaternionicSecondStage
    := (quaternionic_stage2_family stage;
        (quaternionic_stage2_bottom stage,
         (quaternionic_stage2_cone stage, quaternionic_stage2_total stage))).

  Definition requested_target_of_associator
    (associator : forall x y z : Sphere@{Set} 3,
      sphere_multiplication QuaternionAlgebra x
        (sphere_multiplication QuaternionAlgebra y z)
      = sphere_multiplication QuaternionAlgebra
          (sphere_multiplication QuaternionAlgebra x y) z)
    : RequestedQuaternionicSecondStage
    := requested_target_of_stage (quaternionic_stage2_of_associator associator).

  Definition requested_target_of_ninth_defect_null
    (null : stage2_quaternion_ninth_defect = idpath)
    : RequestedQuaternionicSecondStage
    := requested_target_of_stage (quaternionic_stage2_of_null null).

  (** This control has no associativity parameter: the library proves it
      for its standard circle multiplication. *)
  Definition checked_circle_second_stage
    : sig circle_projective2_family <~> Sphere 5
    := equiv_circle_projective2_total_sphere5.
End Client.

Check @requested_target_of_associator.
Check @requested_target_of_ninth_defect_null.
Check @checked_circle_second_stage.
Print Assumptions requested_target_of_associator.
Print Assumptions requested_target_of_ninth_defect_null.
Print Assumptions checked_circle_second_stage.
