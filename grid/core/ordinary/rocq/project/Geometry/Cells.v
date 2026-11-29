(** Integer bounds for signed coordinate charts on the two input cube boundaries. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From HoTT Require Import Classes.interfaces.canonical_names.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm.

Local Open Scope nat_scope.
Local Notation O8 := (octonion integer_ring).
Definition magnitude (x : Int) : nat :=
  match x with posS n | negS n => S n | Int.zero => O end.

Lemma magnitude_nat (n : nat) : magnitude (int_of_nat n) = n.
Proof. destruct n; reflexivity. Qed.
Lemma magnitude_neg (x : Int) : magnitude (-x)%int = magnitude x.
Proof. destruct x; reflexivity. Qed.

Lemma int_square_nat (x : Int)
  : (x * x)%int = int_of_nat (magnitude x * magnitude x).
Proof.
  destruct x as [n| |n].
  - change (negS n) with (-(int_of_nat (S n)))%int at 1 2.
    rewrite int_mul_neg_l, int_mul_neg_r, int_neg_neg. apply int_nat_mul.
  - reflexivity.
  - apply (int_nat_mul (S n) (S n)).
Qed.

Inductive Axis := R0 | R1 | R2 | R3 | R4 | R5 | R6 | R7.
Definition coord (x : O8) (i : Axis) : Int :=
  match i with
  | R0 => re _ (fst x) | R1 => qi _ (fst x)
  | R2 => qj _ (fst x) | R3 => qk _ (fst x)
  | R4 => re _ (snd x) | R5 => qi _ (snd x)
  | R6 => qj _ (snd x) | R7 => qk _ (snd x)
  end.
Definition sum8 (f : Axis -> nat) :=
  (f R0 + f R1 + f R2 + f R3) + (f R4 + f R5 + f R6 + f R7).
Definition sq (n : nat) := n * n.
Definition energy (x : O8) := sum8 (fun i => sq (magnitude (coord x i))).

Lemma energy_int (x : O8) : norm8 integer_ring x = int_of_nat (energy x).
Proof.
  unfold energy, sum8, sq, norm8, norm4, coord.
  repeat rewrite <- int_nat_add. repeat rewrite <- int_square_nat. reflexivity.
Qed.

Lemma energy_product (x y : O8)
  : energy (oct_product integer_ring x y) = energy x * energy y.
Proof.
  refine ((magnitude_nat _)^ @ ap magnitude _ @ magnitude_nat _).
  refine ((energy_int _)^ @ oct_norm_product integer_ring x y @ _).
  rewrite (energy_int x), (energy_int y). apply int_nat_mul.
Qed.

Local Ltac summand :=
  first [apply leq_refl
        |lazymatch goal with |- _ <= ?a + ?b =>
           first [refine (leq_trans _ (leq_add_r a b)); summand
                 |refine (leq_trans _ (leq_add_l b a)); summand]
         end].

Lemma coordinate_lower (x : O8) (i : Axis) : sq (magnitude (coord x i)) <= energy x.
Proof. unfold energy, sum8. destruct i; summand. Qed.

Lemma sum8_constant t : sum8 (fun _ => t) = 8 * t.
Proof.
  unfold sum8. cbn [nat_mul].
  repeat rewrite nat_add_assoc. rewrite nat_add_zero_r. reflexivity.
Qed.

Lemma energy_upper (x : O8) (t : nat) (b : forall i, magnitude (coord x i) <= t)
  : energy x <= 8 * sq t.
Proof.
  rewrite <- sum8_constant. unfold energy, sum8, sq.
  repeat apply nat_add_monotone; apply nat_mul_monotone; apply b.
Qed.

Local Definition test_axes (p : Axis -> nat) (t : nat)
  : {i : Axis & t < p i} + (forall i, p i <= t).
Proof.
  Ltac test_one p t i :=
    destruct (leq_dichotomy (p i) t) as [?|h];
    [ | left; exists i; exact h ].
  test_one p t R0. test_one p t R1. test_one p t R2. test_one p t R3.
  test_one p t R4. test_one p t R5. test_one p t R6. test_one p t R7.
  right. intros []; assumption.
Defined.

Local Lemma sq_scale n m : sq (n*m) = sq n * sq m.
Proof.
  unfold sq.
  rewrite <- (nat_mul_assoc n m (n*m)), (nat_mul_assoc m n m),
    (nat_mul_comm m n), <- (nat_mul_assoc n m m). apply nat_mul_assoc.
Qed.

Local Lemma eight_lt_four_squared k (hk : 0 < k)
  : 8 * sq k < sq (4*k).
Proof.
  rewrite sq_scale.
  refine (nat_mul_r_strictly_monotone (sq k)
    (nat_mul_strictly_monotone hk hk) _).
Qed.

(** A vertex on each input boundary has a coordinate of magnitude N.
    The norm identity gives a product coordinate larger than any threshold
    whose eight squared copies total less than N^4. *)
Theorem product_margin (N t : nat) (x y : O8) (ix iy : Axis)
  (bx : N <= magnitude (coord x ix)) (by_ : N <= magnitude (coord y iy))
  (gap : 8 * sq t < sq (sq N))
  : {i : Axis & t < magnitude (coord (oct_product integer_ring x y) i)}.
Proof.
  destruct (test_axes (fun i => magnitude (coord (oct_product integer_ring x y) i)) t)
    as [choice | small]. 1: exact choice.
  apply Empty_rec. apply (lt_irrefl (8 * sq t)).
  apply (lt_lt_leq_trans gap).
  refine (leq_trans _ (energy_upper _ _ small)).
  rewrite energy_product. apply nat_mul_monotone.
  - exact (leq_trans (nat_mul_monotone bx bx) (coordinate_lower _ ix)).
  - exact (leq_trans (nat_mul_monotone by_ by_) (coordinate_lower _ iy)).
Defined.

Local Lemma margin64 : 8 * sq (16*64) < sq (sq 64).
Proof.
  change (sq 64) with (4*(16*64)).
  apply eight_lt_four_squared. apply leq_succ, leq_zero_l.
Qed.

Definition product_axis64 (x y : O8) (ix iy : Axis)
  (bx : 64 <= magnitude (coord x ix)) (by_ : 64 <= magnitude (coord y iy))
  := product_margin 64 (16*64) x y ix iy bx by_ margin64.

Definition positive_sign (x : Int) : Bool :=
  match x with negS _ => false | _ => true end.
Local Definition signed (b : Bool) (n : nat) :=
  if b then int_of_nat n else (- int_of_nat n)%int.
Local Lemma sign_magnitude x : x = signed (positive_sign x) (magnitude x).
Proof. destruct x; reflexivity. Qed.

Lemma magnitude_mul x y : magnitude (x*y)%int = magnitude x * magnitude y.
Proof.
  refine (ap magnitude (ap011 int_mul (sign_magnitude x) (sign_magnitude y)) @ _).
  destruct (positive_sign x), (positive_sign y); cbn [signed];
    repeat rewrite int_mul_neg_l; repeat rewrite int_mul_neg_r;
    repeat rewrite magnitude_neg; rewrite int_nat_mul; apply magnitude_nat.
Qed.

Local Lemma magnitude_succ x : magnitude (int_succ x) <= S (magnitude x).
Proof. destruct x as [[|n]| |n]; cbn; exact _. Qed.
Local Lemma magnitude_pred x : magnitude (int_pred x) <= S (magnitude x).
Proof. destruct x as [n| |[|n]]; cbn; exact _. Qed.
Lemma magnitude_add x y : magnitude (x+y)%int <= magnitude x + magnitude y.
Proof.
  induction x as [|n IH|n IH] using Int_ind.
  - apply leq_refl.
  - rewrite int_add_succ_l. refine (leq_trans (magnitude_succ _) _).
    destruct n; exact (leq_succ IH).
  - rewrite int_add_pred_l. refine (leq_trans (magnitude_pred _) _).
    destruct n; exact (leq_succ IH).
Qed.

Definition delta (x x' : Int) := magnitude (x - x')%int.
Local Lemma diff_add a b c d : ((a+b)-(c+d) = (a-c)+(b-d))%int.
Proof.
  cbv beta. rewrite int_neg_add.
  rewrite (int_add_assoc (a+b)%int (-c)%int (-d)%int).
  rewrite (int_add_assoc (a-c)%int b (-d)%int).
  rewrite <- (int_add_assoc a b (-c)%int), <- (int_add_assoc a (-c)%int b).
  rewrite (int_add_comm b (-c)%int). reflexivity.
Qed.
Local Lemma diff_mul a b c d : (a*b-c*d = (a-c)*b+c*(b-d))%int.
Proof.
  cbv beta. rewrite int_dist_r, int_dist_l, int_mul_neg_l, int_mul_neg_r.
  rewrite (int_add_assoc (a*b-c*b)%int (c*b)%int (-(c*d))%int),
    <- (int_add_assoc (a*b)%int (-(c*b))%int (c*b)%int), int_add_neg_l, int_add_0_r.
  reflexivity.
Qed.
Local Lemma delta_plus a a' b b' u v (p : delta a a' <= u) (q : delta b b' <= v)
  : delta (a+b)%int (a'+b')%int <= u+v.
Proof.
  unfold delta; rewrite diff_add. exact (leq_trans (magnitude_add _ _) (nat_add_monotone p q)).
Qed.
Local Lemma delta_neg a b : delta (-a)%int (-b)%int = delta a b.
Proof. unfold delta; rewrite <- int_neg_add. apply magnitude_neg. Qed.
Local Lemma delta_product a a' b b' N (ha : magnitude a' <= N) (hb : magnitude b <= N)
  (da : delta a a' <= 1) (db : delta b b' <= 1)
  : delta (a*b)%int (a'*b')%int <= N + N.
Proof.
  unfold delta; rewrite diff_mul. refine (leq_trans (magnitude_add _ _) _).
  rewrite 2 magnitude_mul. apply nat_add_monotone.
  - rewrite <- (nat_mul_one_l N); exact (nat_mul_monotone da hb).
  - rewrite <- (nat_mul_one_r N); exact (nat_mul_monotone ha db).
Qed.

Definition in_cube (N : nat) (x : O8) := forall i, magnitude (coord x i) <= N.
Definition adjacent (x x' : O8) := forall i, delta (coord x i) (coord x' i) <= 1.

Local Ltac axis_fact h :=
  first [exact (h R0) | exact (h R1) | exact (h R2) | exact (h R3)
        |exact (h R4) | exact (h R5) | exact (h R6) | exact (h R7)].
Local Ltac bound_factors hx hx' hy hy' dx dy :=
  repeat first [rewrite magnitude_neg | rewrite delta_neg];
  first [axis_fact hx | axis_fact hx' | axis_fact hy | axis_fact hy'
        |axis_fact dx | axis_fact dy].

Local Ltac sum_bound N hx hx' hy hy' dx dy u v :=
  lazymatch u with
  | @plus _ _ ?a ?b =>
    lazymatch v with @plus _ _ ?c ?d =>
      let p := sum_bound N hx hx' hy hy' dx dy a c in
      let q := sum_bound N hx hx' hy hy' dx dy b d in
      constr:(delta_plus a c b d _ _ p q)
    end
  | @negate _ _ ?a =>
    lazymatch v with @negate _ _ ?b =>
      let p := sum_bound N hx hx' hy hy' dx dy a b in
      constr:(transport (fun z => z <= _) (delta_neg a b)^ p)
    end
  | @mult _ _ ?a ?b =>
    lazymatch v with @mult _ _ ?c ?d =>
      let p := constr:(ltac:(apply (delta_product a c b d N);
                        bound_factors hx hx' hy hy' dx dy)
                        : delta u v <= N + N) in p
    end
  end.

(** Two vertices in the same product cell differ by at most one on each
    input coordinate. Each of the eight signed scalar products changes by
    at most 2N. *)
Theorem product_variation N (x x' y y' : O8)
  (hx : in_cube N x) (hx' : in_cube N x')
  (hy : in_cube N y) (hy' : in_cube N y')
  (dx : adjacent x x') (dy : adjacent y y') (i : Axis)
  : delta (coord (oct_product integer_ring x y) i) (coord (oct_product integer_ring x' y') i) <= 16*N.
Proof.
  destruct x as [a b], x' as [a' b'], y as [c d], y' as [c' d'].
  destruct i; cbv beta iota zeta delta
    [coord oct_product qproduct qneg qstar qadd fst snd re qi qj qk];
  lazymatch goal with |- delta ?u ?v <= _ =>
    let p := sum_bound N hx hx' hy hy' dx dy u v in
    refine (transport (fun t => delta u v <= t) _ p)
  end;
  cbn [nat_mul]; rewrite ?nat_add_zero_r; repeat rewrite nat_add_assoc; reflexivity.
Qed.

Definition has_sign (b : Bool) (x : Int) : Type0 :=
  match b,x with true,posS _ | false,negS _ => Unit | _,_ => Empty end.

Local Lemma delta_pos_neg m n : delta (int_of_nat m) (-(int_of_nat n))%int = m+n.
Proof. unfold delta; cbv beta. rewrite int_neg_neg, int_nat_add. apply magnitude_nat. Qed.
Local Lemma delta_neg_pos m n : delta (-(int_of_nat m))%int (int_of_nat n) = m+n.
Proof. unfold delta; cbv beta. rewrite <- int_neg_add, magnitude_neg, int_nat_add. apply magnitude_nat. Qed.

Lemma margin_keeps_sign (x y : Int) (t : nat) (big : t < magnitude x)
  (near : delta x y <= t) : has_sign (positive_sign x) y.
Proof.
  destruct x as [m| |m], y as [n| |n]; try exact tt.
  all: try exact (Empty_rec (not_lt_zero_r _ big)).
  all: apply Empty_rec; apply (lt_irrefl t); refine (lt_lt_leq_trans big (leq_trans _ near)).
  all: first [rewrite (delta_neg_pos (S m) (S n)); apply leq_add_r
             |rewrite (delta_pos_neg (S m) (S n)); apply leq_add_r
             |unfold delta; cbv beta; rewrite int_add_0_r; apply leq_refl].
Qed.

Theorem product_signed_chart64 (x y : O8) (ix iy : Axis)
  (hx : in_cube 64 x) (hy : in_cube 64 y)
  (bx : 64 <= magnitude (coord x ix)) (by_ : 64 <= magnitude (coord y iy))
  : {i : Axis & {b : Bool & forall x' y',
       in_cube 64 x' -> in_cube 64 y' -> adjacent x x' -> adjacent y y' ->
       has_sign b (coord (oct_product integer_ring x' y') i)}}.
Proof.
  destruct (product_axis64 x y ix iy bx by_) as [i big].
  exists i, (positive_sign (coord (oct_product integer_ring x y) i)).
  intros x' y' hx' hy' dx dy.
  exact (margin_keeps_sign _ _ _ big (product_variation 64 x x' y y' hx hx' hy hy' dx dy i)).
Defined.

Lemma coord_scale (s : Int) (x : O8) (i : Axis) :
  coord (oct_scale integer_ring s x) i = (s * coord x i)%int.
Proof. destruct i; reflexivity. Qed.

Local Lemma positive_scale_sign (n : nat) (b : Bool) (x : Int)
  : has_sign b (int_of_nat (S n)*x)%int = has_sign b x.
Proof.
  destruct x as [m| |m].
  - change (negS m) with (-(int_of_nat (S m)))%int.
    rewrite int_mul_neg_r, int_nat_mul. destruct b; reflexivity.
  - rewrite int_mul_0_r. reflexivity.
  - change (posS m) with (int_of_nat (S m)).
    rewrite int_nat_mul. destruct b; reflexivity.
Qed.

Definition grid_unit64 : O8 := real_oct integer_ring (int_of_nat 64).
Lemma grid_unit_sign_l (x : O8) (i : Axis) (b : Bool)
  : has_sign b (coord (oct_product integer_ring grid_unit64 x) i) = has_sign b (coord x i).
Proof.
  unfold grid_unit64. rewrite oct_real_l, coord_scale. apply positive_scale_sign.
Qed.
Lemma grid_unit_sign_r (x : O8) (i : Axis) (b : Bool)
  : has_sign b (coord (oct_product integer_ring x grid_unit64) i) = has_sign b (coord x i).
Proof.
  unfold grid_unit64. rewrite oct_real_r, coord_scale. apply positive_scale_sign.
Qed.
