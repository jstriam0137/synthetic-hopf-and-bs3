(** The common ternary chart survives separate positive rescalings of
    the two intermediate quaternion products.  This is the directional
    datum absent from a sign-only binary output rectangle.

    No comparison with [finite_multiplication] is claimed here.  To
    obtain that associator, the actual nested cochain sections must be
    related to a directional realization carrying this datum. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars
  Algebra.OctonionNorm Geometry.Cells.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).
Local Notation qs := (qscale R).

Lemma quaternion_coordinate_scale (s : Int) (x : H4) (i : QuaternionAxis) :
  quaternion_coordinate (qs s x) i = (s*quaternion_coordinate x i)%int.
Proof. destruct i; reflexivity. Qed.

Lemma quaternion_positive_scale_sign n b (x : Int) :
  has_sign b (int_of_nat (S n)*x)%int = has_sign b x.
Proof.
  destruct x as [m| |m].
  - change (negS m) with (-(int_of_nat (S m)))%int.
    rewrite int_mul_neg_r, int_nat_mul. destruct b; reflexivity.
  - rewrite int_mul_0_r. reflexivity.
  - change (posS m) with (int_of_nat (S m)).
    rewrite int_nat_mul. destruct b; reflexivity.
Qed.

Lemma quaternion_scale_preserves_sign n b (x : H4) i :
  has_sign b (quaternion_coordinate (qs (int_of_nat (S n)) x) i) =
  has_sign b (quaternion_coordinate x i).
Proof.
  rewrite quaternion_coordinate_scale. apply quaternion_positive_scale_sign.
Qed.

Lemma quaternion_left_directional_sign n b (x y z : H4) i :
  has_sign b (quaternion_coordinate (qm (qs (int_of_nat (S n)) (qm x y)) z) i) =
  has_sign b (quaternion_coordinate (qm (qm x y) z) i).
Proof.
  rewrite qproduct_scale_l. apply quaternion_scale_preserves_sign.
Qed.

Lemma quaternion_right_directional_sign n b (x y z : H4) i :
  has_sign b (quaternion_coordinate (qm x (qs (int_of_nat (S n)) (qm y z))) i) =
  has_sign b (quaternion_coordinate (qm (qm x y) z) i).
Proof.
  rewrite qproduct_scale_r, qproduct_assoc.
  apply quaternion_scale_preserves_sign.
Qed.

(** This is stronger than equality of the two unscaled polynomial signs:
    the two intermediate normalizations may use unrelated positive
    scale factors, varying from vertex to vertex. *)
Theorem quaternion_directional_bracketings_same_sign p q b (x y z : H4) i :
  has_sign b (quaternion_coordinate (qm (qs (int_of_nat (S p)) (qm x y)) z) i) =
  has_sign b (quaternion_coordinate (qm x (qs (int_of_nat (S q)) (qm y z))) i).
Proof.
  exact (quaternion_left_directional_sign p b x y z i @
    (quaternion_right_directional_sign q b x y z i)^).
Qed.

Theorem quaternion_directional_common_chart N (wide : 96 < N)
  (x y z : H4) ix iy iz
  (hy : quaternion_cube N y) (hz : quaternion_cube N z)
  (bx : N <= magnitude (quaternion_coordinate x ix))
  (by_ : N <= magnitude (quaternion_coordinate y iy))
  (bz : N <= magnitude (quaternion_coordinate z iz)) :
  {i : QuaternionAxis & {b : Bool & forall x' y' z' p q,
    quaternion_cube N x' -> quaternion_cube N y' ->
    quaternion_near 1 x x' -> quaternion_near 1 y y' -> quaternion_near 1 z z' ->
    has_sign b (quaternion_coordinate
      (qm (qs (int_of_nat (S p)) (qm x' y')) z') i) *
    has_sign b (quaternion_coordinate
      (qm x' (qs (int_of_nat (S q)) (qm y' z'))) i)}}.
Proof.
  destruct (quaternion_ternary_signed_chart N wide x y z ix iy iz
    hy hz bx by_ bz) as [i [b good]].
  exists i, b. intros x' y' z' p q hx' hy' dx dy dz.
  pose (sign := good x' y' z' hx' hy' dx dy dz).
  split.
  - exact (transport idmap (quaternion_left_directional_sign p b x' y' z' i)^ sign).
  - exact (transport idmap (quaternion_right_directional_sign q b x' y' z' i)^ sign).
Defined.

Definition quaternion_directional_common_chart128 :=
  quaternion_directional_common_chart 128 (_ : 96 < 128).

Print Assumptions quaternion_directional_bracketings_same_sign.
Print Assumptions quaternion_directional_common_chart128.
