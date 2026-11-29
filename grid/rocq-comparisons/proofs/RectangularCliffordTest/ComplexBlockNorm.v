(** The diagonal complex action on any finite number of complex blocks.
    This supplies the universal [2,2k,2k] sums-of-squares identity, including
    k=2 ([2,4,4]) and k=3 ([2,6,6]), without a new large coordinate expansion.
    These are coordinate-algebra theorems; no identification with a HoTT
    sphere or with an original finite-carrier map is asserted here. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Classes.theory.rings.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm.
From RectangularCliffordTest Require Import CliffordArithmetic.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope mc_scope.

Section ComplexBlocks.
  Context (R : CoordinateRing).
  Local Notation C := (cplane R).
  Local Notation embed := (clifford_complex_embed R).

  Lemma complex_embed_norm z : norm4 R (embed z) = cnorm R z.
  Proof.
    unfold clifford_complex_embed, norm4, cnorm; cbn.
    rewrite mult_0_l, !plus_0_r. reflexivity.
  Qed.

  Lemma complex_embed_cmul z w :
    embed (cmul R z w) = qproduct R (embed z) (embed w).
  Proof.
    apply quaternion_ext;
      cbv beta iota zeta delta [clifford_complex_embed cmul qproduct re qi qj qk fst snd];
      repeat first [rewrite mult_0_l | rewrite mult_0_r | rewrite plus_0_l |
        rewrite plus_0_r | rewrite negate_0]; reflexivity.
  Qed.

  Lemma complex_embed_scale t z :
    embed (cscale R t z) = qscale R t (embed z).
  Proof.
    apply quaternion_ext;
      cbv beta iota zeta delta [clifford_complex_embed cscale qscale re qi qj qk fst snd];
      repeat rewrite mult_0_r; reflexivity.
  Qed.

  Lemma complex_embed_injective z w (p : embed z = embed w) : z = w.
  Proof.
    destruct z as [a b], w as [c d]. apply path_prod.
    - exact (ap (re R) p).
    - exact (ap (qi R) p).
  Qed.

  Lemma complex_mul_embed z w :
    clifford_module_mul R z (embed w) = embed (cmul R z w).
  Proof.
    rewrite clifford_module_is_quaternion_left.
    symmetry. exact (complex_embed_cmul z w).
  Qed.

  Theorem complex_norm_multiplicative z w :
    cnorm R (cmul R z w) = cnorm R z * cnorm R w.
  Proof.
    rewrite <- (complex_embed_norm (cmul R z w)).
    rewrite complex_embed_cmul, qproduct_norm, !complex_embed_norm.
    reflexivity.
  Qed.

  Theorem complex_conjugate_inverse_numerator z w :
    cmul R (cconj R z) (cmul R z w) = cscale R (cnorm R z) w.
  Proof.
    apply complex_embed_injective.
    pose (e := clifford_module_inverse_numerator R z (embed w)).
    rewrite (complex_mul_embed z w), (complex_mul_embed (cconj R z) (cmul R z w)),
      <- (complex_embed_scale (cnorm R z) w) in e.
    exact e.
  Qed.

  Fixpoint complex_blocks (k : nat) : Type0 :=
    match k with O => Unit | S n => (C * complex_blocks n)%type end.

  Fixpoint complex_blocks_norm (k : nat) : complex_blocks k -> R :=
    match k as n return (complex_blocks n -> R) with
    | O => fun _ => 0
    | S n => fun x => cnorm R (fst x) + complex_blocks_norm n (snd x)
    end.

  Fixpoint complex_blocks_action (k : nat) (z : C) : complex_blocks k -> complex_blocks k :=
    match k as n return (complex_blocks n -> complex_blocks n) with
    | O => fun _ => tt
    | S n => fun x => (cmul R z (fst x), complex_blocks_action n z (snd x))
    end.

  Fixpoint complex_blocks_scale (k : nat) (t : R) : complex_blocks k -> complex_blocks k :=
    match k as n return (complex_blocks n -> complex_blocks n) with
    | O => fun _ => tt
    | S n => fun x => (cscale R t (fst x), complex_blocks_scale n t (snd x))
    end.

  Theorem complex_blocks_normed_action (k : nat) (z : C) (x : complex_blocks k) :
    complex_blocks_norm k (complex_blocks_action k z x) = cnorm R z * complex_blocks_norm k x.
  Proof.
    revert x. induction k as [|k IH]; intro x.
    - cbn. symmetry. apply mult_0_r.
    - destruct x as [w x]. cbn.
      rewrite complex_norm_multiplicative, IH, plus_mult_distr_l. reflexivity.
  Qed.

  Theorem complex_blocks_inverse_numerator (k : nat) (z : C) (x : complex_blocks k) :
    complex_blocks_action k (cconj R z) (complex_blocks_action k z x) =
      complex_blocks_scale k (cnorm R z) x.
  Proof.
    revert x. induction k as [|k IH]; intro x.
    - reflexivity.
    - destruct x as [w x]. cbn. apply path_prod.
      + apply complex_conjugate_inverse_numerator.
      + apply IH.
  Qed.

  Definition complex_quarter_turn (z : C) : C := (-snd z, fst z).
  Definition complex_negate (z : C) : C := (-fst z, -snd z).
  Fixpoint complex_blocks_J (k : nat) : complex_blocks k -> complex_blocks k :=
    match k as n return (complex_blocks n -> complex_blocks n) with
    | O => fun _ => tt
    | S n => fun x => (complex_quarter_turn (fst x), complex_blocks_J n (snd x))
    end.
  Fixpoint complex_blocks_negate (k : nat) : complex_blocks k -> complex_blocks k :=
    match k as n return (complex_blocks n -> complex_blocks n) with
    | O => fun _ => tt
    | S n => fun x => (complex_negate (fst x), complex_blocks_negate n (snd x))
    end.

  Theorem complex_blocks_J_square (k : nat) (x : complex_blocks k) :
    complex_blocks_J k (complex_blocks_J k x) = complex_blocks_negate k x.
  Proof.
    revert x. induction k as [|k IH]; intro x.
    - reflexivity.
    - destruct x as [w x]. cbn. apply path_prod.
      + reflexivity.
      + apply IH.
  Qed.

  Definition rectangular_244_norm := complex_blocks_normed_action 2.
  Definition rectangular_266_norm := complex_blocks_normed_action 3.
End ComplexBlocks.

Check @complex_blocks_normed_action.
Check @rectangular_244_norm.
Check @rectangular_266_norm.
Print Assumptions complex_blocks_normed_action.
Print Assumptions complex_blocks_inverse_numerator.
Print Assumptions complex_blocks_J_square.
