(** Small commutative rings used by the coordinate calculation. Keeping the
    additive group and integer homomorphism explicit lets the reflection
    proof run entirely against the HoTT libraries compiled with indices-matter. *)
From HoTT Require Import Classes.interfaces.abstract_algebra Classes.theory.rings
  Algebra.AbGroups.Z Spaces.Int.
From HoTT Require Export Algebra.AbGroups.AbelianGroup.

Local Open Scope mc_scope.
Import AdditiveInstances.
Record CoordinateRing := {
  additive :> AbGroup@{Set};
  scalar_mult :: Mult additive;
  scalar_one :: One additive;
  scalar_laws :: IsCRing additive
}.

#[export] Instance scal_plus (R : CoordinateRing) : Plus R := plus_abgroup R.
#[export] Instance scal_zero (R : CoordinateRing) : Zero R := zero_abgroup R.
#[export] Instance scal_negate (R : CoordinateRing) : Negate R := negate_abgroup R.

Definition integer_ring : CoordinateRing.
Proof.
  refine (@Build_CoordinateRing abgroup_Z int_mul 1%int _).
  split.
  - exact (@isabgroup_abgroup abgroup_Z).
  - split; [split; [split| |] | ].
    + exact _.
    + exact int_mul_assoc.
    + exact int_mul_1_l.
    + exact int_mul_1_r.
    + exact int_mul_comm.
  - exact int_dist_l.
Defined.

Definition integer_scalar (R : CoordinateRing) : integer_ring -> R := grp_pow (1 : R).
Local Lemma integer_scalar_mult (R : CoordinateRing) (m n : Int) :
  integer_scalar R (m*n)%int = integer_scalar R m * integer_scalar R n.
Proof.
  unfold integer_scalar. induction m as [|m IH|m IH] using Int_ind.
  - symmetry; apply mult_0_l.
  - rewrite int_mul_succ_l, grp_pow_add, IH, grp_pow_succ.
    change (sg_op (grp_pow (1:R) n) (grp_pow (1:R) m * grp_pow (1:R) n))
      with (grp_pow (1:R) n + grp_pow (1:R) m * grp_pow (1:R) n).
    change (sg_op (1:R) (grp_pow (1:R) m)) with (1 + grp_pow (1:R) m).
    rewrite plus_mult_distr_r, mult_1_l. reflexivity.
  - rewrite int_mul_pred_l, grp_pow_add, IH, grp_pow_pred, grp_pow_neg_inv.
    change (sg_op (inv (1:R)) (grp_pow (1:R) (-m)%int)) with
      ((-1) + grp_pow (1:R) (-m)%int).
    rewrite plus_mult_distr_r, <- negate_mult_l. reflexivity.
Qed.

Definition scalar_map_laws (R : CoordinateRing) : IsSemiRingPreserving (integer_scalar R).
Proof.
  split; split.
  - intros m n; apply grp_pow_add.
  - reflexivity.
  - intros m n; exact (integer_scalar_mult R m n).
  - change ((1 : R) + 0 = 1). apply plus_0_r.
Defined.
