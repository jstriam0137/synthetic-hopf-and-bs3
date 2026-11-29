(** Exact algebra for the first connected-parameter rectangular Clifford
    example [2,4,4].  These identities hold over any CoordinateRing.

    The coordinates are q = x0 + x1 i + x2 j + x3 k = z1 + z2 j,
    so left multiplication by a+bi multiplies BOTH complex coordinates
    by a+bi.  This is not the conjugated second-coordinate convention of
    some other complex-pair charts in the original archive.

    The contraction is supplied by homogeneous polynomial identities.
    Interpreting its positive denominators over the real interval gives
    an orthogonal nullhomotopy.  This file does not identify a real unit
    quadric or a finite-carrier reader with the HoTT sphere. *)
From HoTT Require Import Basics Types Classes.interfaces.abstract_algebra
  Classes.tactics.ring_quote Classes.tactics.ring_tac Classes.theory.rings Spaces.Int.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope mc_scope.

Section CliffordArithmetic.
  Context (R : CoordinateRing).
  Local Notation Q := (quaternion R).
  Local Notation C := (cplane R).

  (** Reuse the original proof-producing ring normalizer. *)
  Local Fixpoint index_lt (i j : nat) : Type0 :=
    match i,j with O,S _ => Unit | S n,S m => index_lt n m | _,_ => Empty end.
  Local Definition index_compare : Trichotomy index_lt.
  Proof.
    intros i. induction i as [|i IH]; intros [|j].
    - right. left. reflexivity.
    - left. exact tt.
    - right. right. exact tt.
    - destruct (IH j) as [p|[p|p]].
      + left. exact p.
      + right. left. exact (ap S p).
      + right. right. exact p.
  Defined.
  Local Definition coeff_hom : AlmostRingPreserving (integer_scalar R) :=
    @ring_mor_almostring_mor integer_ring _ _ _ _ _ (scalar_laws integer_ring)
      R _ _ _ _ _ (scalar_laws R) _ (scalar_map_laws R).
  Local Definition certify := @prove_prequoted integer_ring decidable_paths_int R
    (integer_scalar R) _ _ _ _ _ _ _ _ _ _ coeff_hom
    (@ring_almostring R _ _ _ _ _ (scalar_laws R)) nat _ index_compare.
  Local Ltac quote_poly env t :=
    lazymatch t with
    | @plus _ _ ?u ?v =>
      let p := quote_poly env u in let q := quote_poly env v in constr:(Quoting.Plus p q)
    | @mult _ _ ?u ?v =>
      let p := quote_poly env u in let q := quote_poly env v in constr:(Quoting.Mult p q)
    | @negate _ _ ?u => let p := quote_poly env u in constr:(Quoting.Neg p)
    | @zero _ _ => constr:(@Quoting.Zero nat)
    | @one _ _ => constr:(@Quoting.One nat)
    | _ =>
      let rec lookup n :=
        let v := eval cbv beta iota in (env n) in
        lazymatch t with
        | v => constr:(Quoting.Var n)
        | _ => lazymatch n with
          | 15%nat => fail 1 "unrecognized Clifford scalar:" t
          | _ => let m := constr:(S n) in lookup m
          end
        end in lookup constr:(O)
    end.
  Local Ltac certify_poly env :=
    lazymatch goal with
    | |- ?u = ?v =>
      let p := quote_poly env u in let q := quote_poly env v in
      apply (certify p q env); reflexivity
    end.

  Definition clifford_complex_embed (z : C) : Q := quat R (fst z) (snd z) 0 0.
  Definition clifford_module_mul (z : C) (x : Q) : Q :=
    quat R (fst z * re R x - snd z * qi R x)
      (snd z * re R x + fst z * qi R x)
      (fst z * qj R x - snd z * qk R x)
      (snd z * qj R x + fst z * qk R x).
  Definition clifford_generator (x : Q) : Q :=
    quat R (-qi R x) (re R x) (-qk R x) (qj R x).
  Definition clifford_dot (x y : Q) : R :=
    re R x * re R y + qi R x * qi R y + qj R x * qj R y + qk R x * qk R y.
  Definition clifford_complex_one : C := (1,0).
  Definition clifford_complex_add (z w : C) : C := (fst z + fst w, snd z + snd w).
  Definition clifford_j : Q := quat R 0 0 1 0.

  Local Ltac environment z w x y t :=
    constr:(fun n : nat => match n with
      | 0%nat => fst z | 1%nat => snd z | 2%nat => fst w | 3%nat => snd w
      | 4%nat => re R x | 5%nat => qi R x | 6%nat => qj R x | 7%nat => qk R x
      | 8%nat => re R y | 9%nat => qi R y | 10%nat => qj R y | 11%nat => qk R y
      | _ => t end).
  Local Ltac coordinate_poly z w x y t :=
    cbv beta iota zeta delta [clifford_complex_embed clifford_module_mul
      clifford_generator clifford_dot clifford_complex_one clifford_complex_add clifford_j
      qproduct qstar qscale qneg qadd norm4 qunit qreal cnorm cmul cconj cscale
      re qi qj qk fst snd];
    let env := environment z w x y t in certify_poly env.

  Theorem clifford_module_is_quaternion_left z x :
    clifford_module_mul z x = qproduct R (clifford_complex_embed z) x.
  Proof. apply quaternion_ext; coordinate_poly z z x x (0:R). Qed.

  Theorem clifford_module_norm z x :
    norm4 R (clifford_module_mul z x) = cnorm R z * norm4 R x.
  Proof. coordinate_poly z z x x (0:R). Qed.

  Theorem clifford_module_add_left z w x :
    clifford_module_mul (clifford_complex_add z w) x =
      qadd R (clifford_module_mul z x) (clifford_module_mul w x).
  Proof. apply quaternion_ext; coordinate_poly z w x x (0:R). Qed.

  Theorem clifford_module_add_right z x y :
    clifford_module_mul z (qadd R x y) =
      qadd R (clifford_module_mul z x) (clifford_module_mul z y).
  Proof. apply quaternion_ext; coordinate_poly z z x y (0:R). Qed.

  Theorem clifford_module_scale_left t z x :
    clifford_module_mul (cscale R t z) x = qscale R t (clifford_module_mul z x).
  Proof. apply quaternion_ext; coordinate_poly z z x x t. Qed.

  Theorem clifford_module_scale_right t z x :
    clifford_module_mul z (qscale R t x) = qscale R t (clifford_module_mul z x).
  Proof. apply quaternion_ext; coordinate_poly z z x x t. Qed.

  Theorem clifford_generator_square x :
    clifford_generator (clifford_generator x) = qneg R x.
  Proof. apply quaternion_ext; coordinate_poly clifford_complex_one clifford_complex_one x x (0:R). Qed.

  Theorem clifford_generator_skew x y :
    clifford_dot (clifford_generator x) y = -clifford_dot x (clifford_generator y).
  Proof. coordinate_poly clifford_complex_one clifford_complex_one x y (0:R). Qed.

  Theorem clifford_generator_norm x : norm4 R (clifford_generator x) = norm4 R x.
  Proof. coordinate_poly clifford_complex_one clifford_complex_one x x (0:R). Qed.

  Theorem clifford_module_unit x : clifford_module_mul clifford_complex_one x = x.
  Proof. apply quaternion_ext; coordinate_poly clifford_complex_one clifford_complex_one x x (0:R). Qed.

  Theorem clifford_module_composition z w x :
    clifford_module_mul z (clifford_module_mul w x) =
    clifford_module_mul (cmul R z w) x.
  Proof. apply quaternion_ext; coordinate_poly z w x x (0:R). Qed.

  Theorem clifford_module_inverse_numerator z x :
    clifford_module_mul (cconj R z) (clifford_module_mul z x) = qscale R (cnorm R z) x.
  Proof. apply quaternion_ext; coordinate_poly z z x x (0:R). Qed.

  Theorem clifford_module_unit_norm z (unit : cnorm R z = 1) x :
    norm4 R (clifford_module_mul z x) = norm4 R x.
  Proof. rewrite clifford_module_norm, unit. apply mult_1_l. Qed.

  Definition clifford_rational_s (t : R) := 1 - t*t.
  Definition clifford_rational_c (t : R) := t+t.
  Definition clifford_rational_d (t : R) := 1 + t*t.
  Definition clifford_contraction_numerator (t : R) (z : C) : Q :=
    quat R (clifford_rational_s t * fst z) (clifford_rational_s t * snd z)
      (clifford_rational_c t) 0.
  Definition clifford_based_numerator (t : R) (z : C) : Q :=
    qproduct R (clifford_contraction_numerator t z)
      (qstar R (clifford_contraction_numerator t clifford_complex_one)).

  Local Ltac contraction_poly z t :=
    cbv beta iota zeta delta [clifford_based_numerator clifford_contraction_numerator
      clifford_rational_s clifford_rational_c clifford_rational_d];
    coordinate_poly z z (qunit R) (qunit R) t.

  Theorem clifford_pythagorean_numerators t :
    clifford_rational_s t * clifford_rational_s t +
      clifford_rational_c t * clifford_rational_c t =
      clifford_rational_d t * clifford_rational_d t.
  Proof. contraction_poly clifford_complex_one t. Qed.

  Theorem clifford_contraction_norm_defect t z :
    norm4 R (clifford_contraction_numerator t z) -
      clifford_rational_d t * clifford_rational_d t =
      clifford_rational_s t * clifford_rational_s t * (cnorm R z - 1).
  Proof. contraction_poly z t. Qed.

  Theorem clifford_contraction_unit_norm t z (unit : cnorm R z = 1) :
    norm4 R (clifford_contraction_numerator t z) =
      clifford_rational_d t * clifford_rational_d t.
  Proof.
    pose (e := clifford_contraction_norm_defect t z).
    rewrite unit in e.
    apply (right_cancellation (+) (-(clifford_rational_d t * clifford_rational_d t))).
    rewrite e. rewrite !plus_negate_r, mult_0_r. reflexivity.
  Qed.

  Theorem clifford_contraction_start z :
    clifford_contraction_numerator 0 z = clifford_complex_embed z.
  Proof. apply quaternion_ext; contraction_poly z (0:R). Qed.

  Theorem clifford_contraction_end z :
    clifford_contraction_numerator 1 z = qscale R (1+1) clifford_j.
  Proof. apply quaternion_ext; contraction_poly z (1:R). Qed.

  Theorem clifford_based_norm_defect t z :
    norm4 R (clifford_based_numerator t z) -
      (clifford_rational_d t * clifford_rational_d t) *
      (clifford_rational_d t * clifford_rational_d t) =
      (clifford_rational_d t * clifford_rational_d t) *
      (clifford_rational_s t * clifford_rational_s t) * (cnorm R z - 1).
  Proof. contraction_poly z t. Qed.

  Theorem clifford_based_start z :
    clifford_based_numerator 0 z = clifford_complex_embed z.
  Proof. apply quaternion_ext; contraction_poly z (0:R). Qed.

  Theorem clifford_based_end z :
    clifford_based_numerator 1 z = qscale R ((1+1)*(1+1)) (qunit R).
  Proof. apply quaternion_ext; contraction_poly z (1:R). Qed.

  Theorem clifford_based_at_unit t :
    clifford_based_numerator t clifford_complex_one =
      qscale R (clifford_rational_d t * clifford_rational_d t) (qunit R).
  Proof. apply quaternion_ext; contraction_poly clifford_complex_one t. Qed.

  Definition rectangular_hopf_polynomial (z : C) (x : Q) : (R * Q)%type :=
    (cnorm R z - norm4 R x, qscale R (1+1) (clifford_module_mul z x)).
  Definition rectangular_norm5 (y : (R * Q)%type) : R :=
    fst y * fst y + norm4 R (snd y).

  Theorem rectangular_hopf_norm z x :
    rectangular_norm5 (rectangular_hopf_polynomial z x) =
      (cnorm R z + norm4 R x) * (cnorm R z + norm4 R x).
  Proof.
    cbv beta iota zeta delta [rectangular_norm5 rectangular_hopf_polynomial].
    coordinate_poly z z x x (0:R).
  Qed.
End CliffordArithmetic.

Print Assumptions clifford_module_norm.
Print Assumptions clifford_generator_square.
Print Assumptions clifford_generator_skew.
Print Assumptions clifford_contraction_norm_defect.
Print Assumptions clifford_based_norm_defect.
Print Assumptions rectangular_hopf_norm.
