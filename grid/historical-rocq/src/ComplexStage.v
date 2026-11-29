From HoTT Require Import Basics Types.
Require Import HoTT.Classes.interfaces.abstract_algebra.
Require Import HoTT.Colimits.Pushout.
Require Import HoTT.Cubical.DPath HoTT.Cubical.PathSquare.
Require Import HoTT.Homotopy.CayleyDickson.
Require Import HoTT.Homotopy.HSpace.Core.
Require Import HoTT.Homotopy.Suspension.
Require Import HoTT.Pointed.pSusp.
Require Import HoTT.Homotopy.HSpaceS1.
Require Import HoTT.Spaces.Spheres.

Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(**
  The first concrete stage of the proposed iteration.

  [Sphere 0] is the sphere of imaginary units in the complex numbers.  Its
  negation is the antipodal map.  Suspending it gives [Sphere 1], equipped
  below with the multiplication already implemented in [HSpaceS1].

  No axioms specific to octonions, and no admitted proofs, occur in this
  file.  The three named types at the end are the remaining laws needed to
  package this data as a [CayleyDicksonImaginaroid (Sphere 0)].
*)

Section ComplexStage.

  Context `{Univalence}.

  Definition complex_loop
    : @North (Sphere 0) = North
    := merid North @ (merid South)^.

  #[export] Instance negate_sphere0 : Negate (Sphere 0)
    := susp_neg Empty.

  #[export] Instance involutive_negate_sphere0
    : Involutive negate_sphere0
    := susp_neg_inv Empty.

  Definition complex_susp_hspace : IsHSpace (psusp (Sphere 0))
    := hspace_s1.

  Lemma ap_complex_conjugate_loop
    : ap (conjugate_susp (Sphere 0) negate_sphere0) complex_loop
      = complex_loop^.
  Proof.
    unfold complex_loop, conjugate_susp, negate_sphere0.
    rewrite ap_pp, ap_V.
    rewrite 2 functor_susp_beta_merid.
    rewrite inv_pp, inv_V.
    reflexivity.
  Defined.

  Lemma ap_binary_diagonal
    {X A B C : Type} (f : A -> B -> C) (g : X -> A) (h : X -> B)
    {x y : X} (p : x = y)
    : ap (fun z => f (g z) (h z)) p
      = ap011 f (ap g p) (ap h p).
  Proof.
    destruct p; reflexivity.
  Defined.

  Lemma ap_sgop_s1_right_unit
    (p : @North (Sphere 0) = North)
    : ap (fun x : Sphere 1 => sgop_s1 x North) p = p.
  Proof.
    pose proof (sq_path^-1 (ap_nat rightidentity_s1 p)) as q.
    cbn in q.
    rewrite concat_p1, concat_1p, ap_idmap in q.
    exact q.
  Defined.

  Lemma ap_sgop_s1_left_unit
    (p : @North (Sphere 0) = North)
    : ap (fun x : Sphere 1 => sgop_s1 North x) p = p.
  Proof.
    pose proof (sq_path^-1 (ap_nat leftidentity_s1 p)) as q.
    cbn in q.
    rewrite concat_p1, concat_1p, ap_idmap in q.
    exact q^.
  Defined.

  Lemma complex_conjugate_north
    : conjugate_susp (Sphere 0) negate_sphere0 North = North.
  Proof.
    reflexivity.
  Defined.

  Lemma ap_complex_norm_loop
    : ap (fun x : Sphere 1 =>
            sgop_s1 (conjugate_susp (Sphere 0) negate_sphere0 x) x)
        complex_loop
      = 1.
  Proof.
    rewrite ap_binary_diagonal.
    rewrite ap_complex_conjugate_loop.
    rewrite ap011_is_ap.
    rewrite ap_sgop_s1_right_unit.
    rewrite (ap_idmap complex_loop).
    change (complex_loop^ @
      ap (fun y : Sphere 1 => sgop_s1 North y) complex_loop = 1).
    rewrite ap_sgop_s1_left_unit.
    apply concat_Vp.
  Defined.

  #[export] Instance complex_conjugate_left_inverse
    : @LeftInverse (Susp (Sphere 0)) (Susp (Sphere 0))
        (Susp (Sphere 0)) sgop_s1
        (conjugate_susp (Sphere 0) negate_sphere0) North.
  Proof.
    intro x; revert x.
    srapply Sph1_ind.
    1: reflexivity.
    apply dp_paths_Fl.
    rewrite ap_complex_norm_loop.
    apply concat_1p.
  Defined.

  Lemma complex_double_conjugate (x : Sphere 1)
    : x = conjugate_susp (Sphere 0) negate_sphere0
        (conjugate_susp (Sphere 0) negate_sphere0 x).
  Proof.
    refine ((leftidentity_s1 x)^ @ _).
    refine ((ap (fun t => sgop_s1 t x)
      ((left_inverse
        (conjugate_susp (Sphere 0) negate_sphere0 x))^)) @ _).
    refine ((associativity
      (conjugate_susp (Sphere 0) negate_sphere0
        (conjugate_susp (Sphere 0) negate_sphere0 x))
      (conjugate_susp (Sphere 0) negate_sphere0 x) x)^ @ _).
    refine ((ap
      (sgop_s1
        (conjugate_susp (Sphere 0) negate_sphere0
          (conjugate_susp (Sphere 0) negate_sphere0 x)))
      (left_inverse x)) @ _).
    exact (rightidentity_s1 _).
  Defined.

  #[export] Instance complex_conjugate_right_inverse
    : @RightInverse (Susp (Sphere 0)) (Susp (Sphere 0))
        (Susp (Sphere 0)) sgop_s1
        (conjugate_susp (Sphere 0) negate_sphere0) North.
  Proof.
    intro x.
    refine ((ap
      (fun y => sgop_s1 y
        (conjugate_susp (Sphere 0) negate_sphere0 x))
      (complex_double_conjugate x)) @ _).
    exact (left_inverse
      (conjugate_susp (Sphere 0) negate_sphere0 x)).
  Defined.

  Lemma sgop_s1_cancel_right (x y z : Sphere 1)
    : sgop_s1 x z = sgop_s1 y z -> x = y.
  Proof.
    intro p.
    refine ((rightidentity_s1 x)^ @ _).
    refine ((ap (sgop_s1 x) ((right_inverse z)^)) @ _).
    refine ((associativity x z
      (conjugate_susp (Sphere 0) negate_sphere0 z)) @ _).
    refine ((ap
      (fun t => sgop_s1 t
        (conjugate_susp (Sphere 0) negate_sphere0 z)) p) @ _).
    refine ((associativity y z
      (conjugate_susp (Sphere 0) negate_sphere0 z))^ @ _).
    refine ((ap (sgop_s1 y) (right_inverse z)) @ _).
    exact (rightidentity_s1 y).
  Defined.

  #[export] Instance complex_conjugate_distr
    : @DistrOpp (Susp (Sphere 0)) sgop_s1
        (conjugate_susp (Sphere 0) negate_sphere0).
  Proof.
    intros x y.
    apply (sgop_s1_cancel_right _ _ (sgop_s1 x y)).
    transitivity (@North (Sphere 0)).
    1: apply left_inverse.
    symmetry.
    refine ((associativity
      (conjugate_susp (Sphere 0) negate_sphere0 y)
      (conjugate_susp (Sphere 0) negate_sphere0 x)
      (sgop_s1 x y))^ @ _).
    refine ((ap
      (sgop_s1 (conjugate_susp (Sphere 0) negate_sphere0 y))
      (associativity
        (conjugate_susp (Sphere 0) negate_sphere0 x) x y)) @ _).
    refine ((ap
      (sgop_s1 (conjugate_susp (Sphere 0) negate_sphere0 y))
      (ap (fun t => sgop_s1 t y) (left_inverse x))) @ _).
    refine ((ap
      (sgop_s1 (conjugate_susp (Sphere 0) negate_sphere0 y))
      (leftidentity_s1 y)) @ _).
    apply left_inverse.
  Defined.

  Definition complex_south_loop
    : @South (Sphere 0) = South
    := (merid South)^ @ merid North.

  Lemma ap_complex_negate_loop
    : ap (negate_susp (Sphere 0) negate_sphere0) complex_loop
      = complex_south_loop.
  Proof.
    unfold negate_susp.
    rewrite ap_compose.
    rewrite ap_complex_conjugate_loop.
    rewrite ap_V.
    unfold complex_loop, complex_south_loop, susp_neg.
    rewrite ap_pp, ap_V.
    rewrite 2 Susp_rec_beta_merid.
    rewrite inv_pp, inv_V.
    exact (1 @@ inv_V (merid North)).
  Defined.

  Lemma s1_turn_south
    : s1_turn (@South (Sphere 0)) = complex_south_loop.
  Proof.
    unfold s1_turn, Sph1_ind.
    transitivity
      (transport (fun x : Sphere 1 => x = x) (merid South) complex_loop).
    1: unfold Susp_ind, South; reflexivity.
    rewrite transport_paths_lr.
    unfold complex_loop, complex_south_loop.
    rewrite 2 concat_pp_p, concat_Vp, concat_p1.
    reflexivity.
  Defined.

  Lemma ap_sgop_s1_right_south_loop
    : ap (fun y : Sphere 1 => sgop_s1 y South) complex_loop
      = complex_south_loop.
  Proof.
    unfold sgop_s1.
    rewrite Sph1_rec_beta_loop.
    apply s1_turn_south.
  Defined.

  Lemma complex_negate_as_mul_south
    : forall y : Sphere 1,
        negate_susp (Sphere 0) negate_sphere0 y = sgop_s1 y South.
  Proof.
    srapply Sph1_ind.
    1: reflexivity.
    apply dp_paths_FlFr.
    rewrite ap_complex_negate_loop.
    rewrite ap_sgop_s1_right_south_loop.
    rewrite concat_p1.
    apply concat_Vp.
  Defined.

  #[export] Instance complex_factorneg_right
    : @FactorNegRight (Susp (Sphere 0))
        (negate_susp (Sphere 0) negate_sphere0) sgop_s1.
  Proof.
    intros x y.
    change (sgop_s1 x (negate_susp (Sphere 0) negate_sphere0 y)
      = negate_susp (Sphere 0) negate_sphere0 (sgop_s1 x y)).
    rewrite 2 complex_negate_as_mul_south.
    apply associativity.
  Defined.

  #[export] Instance imaginaroid_sphere0
    : CayleyDicksonImaginaroid (Sphere 0) := {}.

  (** Names for the three fields, now all inhabited above. *)
  Definition complex_factorneg_type : Type
    := @FactorNegRight (Susp (Sphere 0))
         (negate_susp (Sphere 0) negate_sphere0) sgop_s1.

  Definition complex_conjugate_inverse_type : Type
    := @LeftInverse (Susp (Sphere 0)) (Susp (Sphere 0))
         (Susp (Sphere 0)) sgop_s1
         (conjugate_susp (Sphere 0) negate_sphere0) North.

  Definition complex_conjugate_distr_type : Type
    := @DistrOpp (Susp (Sphere 0)) sgop_s1
         (conjugate_susp (Sphere 0) negate_sphere0).

End ComplexStage.
