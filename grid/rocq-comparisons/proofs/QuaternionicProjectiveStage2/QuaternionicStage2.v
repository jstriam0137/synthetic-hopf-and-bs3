(** The exact quaternionic second-stage target, and its construction
    from the explicit associativity obstruction in the supplements.

    IMPORTANT: the constructors are conditional.  This file does not
    supply a closed untruncated associator or a nullhomotopy.  The null
    constructor uses the explicitly aligned NEW Stage2Defect interface. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations Spaces.Spheres
  Colimits.Pushout Homotopy.HSpace.Core.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Spheres.Hopf
  Homotopy.SphericalNormalization.
From QuaternionicAssociativity Require Import FiniteQuaternionAssociator.
From QuaternionicProjectiveStage2 Require Import SphericalStage2 Stage2Defect.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

(** Preserve the accepted arithmetic constants during conversion.  Their
    checked bodies are not needed to identify the Hopf-family assembly. *)
Local Opaque finite_multiplication isequiv_finite_left_translation
  isequiv_finite_right_translation.

Section QuaternionicSecondStage.
  Context `{Univalence}.
  Local Notation Q := (psphere@{Set} 3).
  Local Notation M := (sphere_hspace QuaternionAlgebra).

  (** Use exactly the translation witnesses employed by the accepted
      Hopf family, preserving its actual universe-valued gluing map. *)
  Local Definition quaternionic_left :=
    spherical_normalized_left 3 (finite_multiplication QuaternionAlgebra)
      (isequiv_finite_left_translation QuaternionAlgebra)
      (isequiv_finite_right_translation QuaternionAlgebra).

  Local Definition quaternionic_right :=
    spherical_normalized_right 3 (finite_multiplication QuaternionAlgebra)
      (isequiv_finite_left_translation QuaternionAlgebra)
      (isequiv_finite_right_translation QuaternionAlgebra).

  Definition quaternionic_projective2 : Type
    := Pushout (const_tt (Sphere@{Set} 7)) quaternionic_projection.

  Definition quaternionic_projective2_bottom
    : Sphere@{Set} 4 -> quaternionic_projective2 := pushr.

  Definition quaternionic_projective2_cone : quaternionic_projective2
    := pushl tt.

  Record QuaternionicStage2 := {
    quaternionic_stage2_family : quaternionic_projective2 -> Type;
    quaternionic_stage2_bottom : forall b : Sphere@{Set} 4,
      quaternionic_stage2_family (quaternionic_projective2_bottom b)
        = hopf_family QuaternionAlgebra b;
    quaternionic_stage2_cone :
      quaternionic_stage2_family quaternionic_projective2_cone
        = Sphere@{Set} 3;
    quaternionic_stage2_total :
      sig quaternionic_stage2_family <~> Sphere@{Set} 11
  }.

  Definition quaternionic_stage2_of_associator
    (associator : finite_quaternion_associator) : QuaternionicStage2.
  Proof.
    refine {| quaternionic_stage2_family :=
      sphere_second_projective_family 3 M quaternionic_left
        quaternionic_right associator;
      quaternionic_stage2_total :=
      equiv_sphere_second_projective_total 3 M quaternionic_left
        quaternionic_right associator |}.
    - intro b; reflexivity.
    - reflexivity.
  Defined.

  (** The literal-family identification above has unfolded the assembly.
      Subsequent obstruction lemmas need only its named H-space value. *)
  Local Opaque sphere_hspace.

  Definition quaternionic_stage2_of_null
    (null : stage2_quaternion_ninth_defect = idpath)
    : QuaternionicStage2
    := quaternionic_stage2_of_associator
       (stage2_associator_of_defect_null null).

  Definition quaternionic_stage2_projection (stage : QuaternionicStage2)
    : Sphere@{Set} 11 -> quaternionic_projective2
    := pr1 o (quaternionic_stage2_total stage)^-1.

  Definition quaternionic_stage2_projection_total
    (stage : QuaternionicStage2)
    (u : sig (quaternionic_stage2_family stage))
    : quaternionic_stage2_projection stage
        (quaternionic_stage2_total stage u) = u.1
    := ap pr1 (eissect (quaternionic_stage2_total stage) u).

  Definition equiv_quaternionic_stage2_fiber
    (stage : QuaternionicStage2) (b : quaternionic_projective2)
    : hfiber (quaternionic_stage2_projection stage) b
      <~> quaternionic_stage2_family stage b.
  Proof.
    refine ((hfiber_fibration b (quaternionic_stage2_family stage))^-1 oE _).
    exact (equiv_functor_hfiber
      (f := quaternionic_stage2_projection stage) (g := pr1)
      (h := (quaternionic_stage2_total stage)^-1%equiv)
      (k := equiv_idmap _) (fun _ => idpath) b).
  Defined.

  Definition equiv_quaternionic_stage2_cone_fiber
    (stage : QuaternionicStage2)
    : hfiber (quaternionic_stage2_projection stage)
        quaternionic_projective2_cone <~> Sphere@{Set} 3
    := equiv_path _ _ (quaternionic_stage2_cone stage)
       oE equiv_quaternionic_stage2_fiber stage quaternionic_projective2_cone.

  Definition merely_quaternionic_stage2_family_spheres
    (stage : QuaternionicStage2) (z : quaternionic_projective2)
    : merely (quaternionic_stage2_family stage z <~> Sphere@{Set} 3).
  Proof.
    simple refine (@Pushout_ind (Sphere@{Set} 7) Unit (Sphere@{Set} 4)
      (const_tt (Sphere@{Set} 7)) quaternionic_projection
      (fun w => merely (quaternionic_stage2_family stage w <~> Sphere@{Set} 3))
      _ _ _ z).
    - intros []. exact (tr (equiv_path _ _ (quaternionic_stage2_cone stage))).
    - intro b.
      refine (Trunc_rec _ (merely_spherical_hopf_fibers QuaternionAlgebra b)).
      intro chart.
      exact (tr (chart oE (equiv_hopf_fiber QuaternionAlgebra b)^-1%equiv
        oE equiv_path _ _ (quaternionic_stage2_bottom stage b))).
    - intro x. apply path_ishprop.
  Defined.

  Definition merely_quaternionic_stage2_projection_fibers
    (stage : QuaternionicStage2) (z : quaternionic_projective2)
    : merely (hfiber (quaternionic_stage2_projection stage) z
        <~> Sphere@{Set} 3).
  Proof.
    refine (Trunc_rec _ (merely_quaternionic_stage2_family_spheres stage z)).
    intro chart.
    exact (tr (chart oE equiv_quaternionic_stage2_fiber stage z)).
  Defined.
End QuaternionicSecondStage.

Check @quaternionic_stage2_of_associator.
Check @quaternionic_stage2_of_null.
Print Assumptions quaternionic_stage2_of_associator.
Print Assumptions quaternionic_stage2_of_null.
Print Assumptions equiv_quaternionic_stage2_cone_fiber.
Print Assumptions merely_quaternionic_stage2_projection_fibers.
