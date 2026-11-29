(** A replacement for the false requirement that two nested binary
    rectangles intersect.  A polynomial value and any representative
    sharing one of its strict coordinate signs can be joined by a
    homogeneous straight segment that never reaches zero.  Multiplying
    this segment by any nonzero octonion also never reaches zero.

    The statement is arithmetic.  Realizing this segment as a homotopy
    between the existing coherent carrier sections is a separate task. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars
  Algebra.OctonionNorm Geometry.Cells.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation O8 := (octonion R).
Local Notation op := (oct_product R).

Definition octonion_homogeneous_segment (a b : nat) (x y : O8) : O8 :=
  (qadd R (qscale R (int_of_nat a) (fst x)) (qscale R (int_of_nat b) (fst y)),
   qadd R (qscale R (int_of_nat a) (snd x)) (qscale R (int_of_nat b) (snd y))).

Lemma homogeneous_segment_coordinate a b x y i :
  coord (octonion_homogeneous_segment a b x y) i =
  (int_of_nat a * coord x i + int_of_nat b * coord y i)%int.
Proof. destruct i; reflexivity. Qed.

Lemma sign_closed_under_sum b (x y : Int)
  (hx : has_sign b x) (hy : has_sign b y) : has_sign b (x+y)%int.
Proof.
  destruct b, x as [n| |n], y as [m| |m];
    try exact (Empty_rec hx); try exact (Empty_rec hy).
  - change (posS n) with (int_of_nat (S n)).
    change (posS m) with (int_of_nat (S m)).
    rewrite int_nat_add. exact tt.
  - change (negS n) with (-(int_of_nat (S n)))%int.
    change (negS m) with (-(int_of_nat (S m)))%int.
    rewrite <- int_neg_add, int_nat_add. exact tt.
Qed.

Lemma sign_closed_under_positive_scale b n (x : Int)
  (hx : has_sign b x) : has_sign b (int_of_nat (S n)*x)%int.
Proof.
  destruct b, x; try exact (Empty_rec hx).
  - change (posS n0) with (int_of_nat (S n0)).
    rewrite int_nat_mul. exact tt.
  - change (negS n0) with (-(int_of_nat (S n0)))%int.
    rewrite int_mul_neg_r, int_nat_mul. exact tt.
Qed.

Lemma sign_closed_under_homogeneous_sum b a c (x y : Int)
  (positive : 0 < a+c) (hx : has_sign b x) (hy : has_sign b y) :
  has_sign b (int_of_nat a*x + int_of_nat c*y)%int.
Proof.
  destruct a as [|a], c as [|c].
  - exact (Empty_rec (not_lt_zero_r _ positive)).
  - rewrite int_mul_0_l, int_add_0_l.
    exact (sign_closed_under_positive_scale b c y hy).
  - rewrite int_mul_0_l, int_add_0_r.
    exact (sign_closed_under_positive_scale b a x hx).
  - exact (sign_closed_under_sum b _ _
      (sign_closed_under_positive_scale b a x hx)
      (sign_closed_under_positive_scale b c y hy)).
Qed.

Theorem homogeneous_segment_keeps_chart a b (positive : 0 < a+b)
  (x y : O8) i sign (hx : has_sign sign (coord x i))
  (hy : has_sign sign (coord y i)) :
  has_sign sign (coord (octonion_homogeneous_segment a b x y) i).
Proof.
  rewrite homogeneous_segment_coordinate.
  exact (sign_closed_under_homogeneous_sum sign a b _ _ positive hx hy).
Qed.

Definition SignedOctonion (x : O8) :=
  {i : Axis & {b : Bool & has_sign b (coord x i)}}.

Lemma signed_coordinate_magnitude b (x : Int) (h : has_sign b x) :
  1 <= magnitude x.
Proof.
  destruct b, x; try exact (Empty_rec h); exact (leq_succ (leq_zero_l _)).
Qed.

Lemma nonzero_coordinate_sign (x : Int) (h : 0 < magnitude x) :
  has_sign (positive_sign x) x.
Proof. destruct x; try exact tt. exact (Empty_rec (not_lt_zero_r _ h)). Qed.

Definition signed_octonion_product (x y : O8)
  (hx : SignedOctonion x) (hy : SignedOctonion y) : SignedOctonion (op x y).
Proof.
  destruct hx as [ix [bx sx]], hy as [iy [by_ sy]].
  destruct (product_margin 1 0 x y ix iy
    (signed_coordinate_magnitude bx _ sx)
    (signed_coordinate_magnitude by_ _ sy) (_ : 8*sq 0 < sq (sq 1))) as [i h].
  exists i, (positive_sign (coord (op x y) i)).
  exact (nonzero_coordinate_sign _ h).
Defined.

Definition homogeneous_segment_nonvanishing a b (positive : 0 < a+b)
  (x y : O8) i sign (hx : has_sign sign (coord x i))
  (hy : has_sign sign (coord y i)) :
  SignedOctonion (octonion_homogeneous_segment a b x y) :=
  (i;sign;homogeneous_segment_keeps_chart a b positive x y i sign hx hy).

Theorem outer_homogeneous_segment_nonvanishing a b (positive : 0 < a+b)
  (x y z : O8) i sign (hx : has_sign sign (coord x i))
  (hy : has_sign sign (coord y i)) (hz : SignedOctonion z) :
  SignedOctonion (op (octonion_homogeneous_segment a b x y) z) *
  SignedOctonion (op z (octonion_homogeneous_segment a b x y)).
Proof.
  pose (segment := homogeneous_segment_nonvanishing a b positive x y i sign hx hy).
  exact (signed_octonion_product _ _ segment hz, signed_octonion_product _ _ hz segment).
Defined.

Print Assumptions homogeneous_segment_keeps_chart.
Print Assumptions outer_homogeneous_segment_nonvanishing.
