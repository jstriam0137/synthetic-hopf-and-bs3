(** Quantitative, four-coordinate control for a direct quaternionic
    ternary carrier.  These are integer certificates, not an associator
    of the sphere multiplication.

    In particular, a product of three vertices in [-N,N]^4 varies by at
    most 48 * N^2 on a product of unit cells.  The norm identity supplies a
    common signed coordinate as soon as N > 96.  This retains the actual
    intermediate quaternion, instead of replacing it by an orthant
    corner as the original binary output rectangle does. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From HoTT Require Import Classes.interfaces.canonical_names.
From SyntheticHopf Require Import Algebra.CoordinateScalars
  Algebra.OctonionNorm Geometry.Cells.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).

Inductive QuaternionAxis := Q0 | Q1 | Q2 | Q3.

Definition quaternion_coordinate (x : H4) (i : QuaternionAxis) : Int :=
  match i with
  | Q0 => re R x | Q1 => qi R x | Q2 => qj R x | Q3 => qk R x
  end.

Definition quaternion_cube (N : nat) (x : H4) :=
  forall i, magnitude (quaternion_coordinate x i) <= N.

Definition quaternion_near (D : nat) (x y : H4) :=
  forall i, delta (quaternion_coordinate x i) (quaternion_coordinate y i) <= D.

Definition quaternion_energy (x : H4) :=
  sq (magnitude (re R x)) + sq (magnitude (qi R x)) +
  sq (magnitude (qj R x)) + sq (magnitude (qk R x)).

Lemma quaternion_energy_int (x : H4) :
  norm4 R x = int_of_nat (quaternion_energy x).
Proof.
  unfold quaternion_energy, sq, norm4.
  repeat rewrite <- int_nat_add.
  repeat rewrite <- int_square_nat.
  reflexivity.
Qed.

Lemma quaternion_energy_product (x y : H4) :
  quaternion_energy (qm x y) = quaternion_energy x * quaternion_energy y.
Proof.
  refine ((magnitude_nat _)^ @ ap magnitude _ @ magnitude_nat _).
  refine ((quaternion_energy_int _)^ @ qproduct_norm R x y @ _).
  rewrite (quaternion_energy_int x), (quaternion_energy_int y).
  apply int_nat_mul.
Qed.

Local Ltac summand :=
  first [apply leq_refl
        |lazymatch goal with |- _ <= ?a + ?b =>
           first [refine (leq_trans _ (leq_add_r a b)); summand
                 |refine (leq_trans _ (leq_add_l b a)); summand]
         end].

Lemma quaternion_coordinate_lower (x : H4) (i : QuaternionAxis) :
  sq (magnitude (quaternion_coordinate x i)) <= quaternion_energy x.
Proof. unfold quaternion_energy. destruct i; cbn [quaternion_coordinate]; summand. Qed.

Lemma quaternion_energy_upper (x : H4) (N : nat)
  (h : quaternion_cube N x) : quaternion_energy x <= 4 * sq N.
Proof.
  unfold quaternion_energy.
  change (4 * sq N) with (sq N + (sq N + (sq N + (sq N + 0)))).
  rewrite nat_add_zero_r. repeat rewrite nat_add_assoc.
  repeat apply nat_add_monotone; apply nat_mul_monotone;
    first [exact (h Q0) | exact (h Q1) | exact (h Q2) | exact (h Q3)].
Qed.

Local Definition quaternion_test_axes (f : QuaternionAxis -> nat) (t : nat) :
  {i : QuaternionAxis & t < f i} + (forall i, f i <= t).
Proof.
  destruct (leq_dichotomy (f Q0) t) as [h0|h0].
  2: exact (inl (Q0;h0)).
  destruct (leq_dichotomy (f Q1) t) as [h1|h1].
  2: exact (inl (Q1;h1)).
  destruct (leq_dichotomy (f Q2) t) as [h2|h2].
  2: exact (inl (Q2;h2)).
  destruct (leq_dichotomy (f Q3) t) as [h3|h3].
  2: exact (inl (Q3;h3)).
  right. intros []; assumption.
Defined.

Local Lemma directional_diff_add a b c d :
  ((a + b)-(c + d) = (a-c) + (b-d))%int.
Proof.
  cbv beta. rewrite int_neg_add.
  rewrite (int_add_assoc (a + b)%int (-c)%int (-d)%int).
  rewrite (int_add_assoc (a-c)%int b (-d)%int).
  rewrite <- (int_add_assoc a b (-c)%int), <- (int_add_assoc a (-c)%int b).
  rewrite (int_add_comm b (-c)%int). reflexivity.
Qed.

Local Lemma directional_diff_mul a b c d :
  (a * b-c * d = (a-c) * b + c * (b-d))%int.
Proof.
  cbv beta. rewrite int_dist_r, int_dist_l, int_mul_neg_l, int_mul_neg_r.
  rewrite (int_add_assoc (a * b-c * b)%int (c * b)%int (-(c * d))%int),
    <- (int_add_assoc (a * b)%int (-(c * b))%int (c * b)%int),
    int_add_neg_l, int_add_0_r.
  reflexivity.
Qed.

Local Lemma directional_delta_plus a a' b b' u v
  (p : delta a a' <= u) (q : delta b b' <= v) :
  delta (a + b)%int (a'+b')%int <= u + v.
Proof.
  unfold delta. rewrite directional_diff_add.
  exact (leq_trans (magnitude_add _ _) (nat_add_monotone p q)).
Qed.

Local Lemma directional_delta_neg a b :
  delta (-a)%int (-b)%int = delta a b.
Proof. unfold delta. rewrite <- int_neg_add. apply magnitude_neg. Qed.

Local Lemma directional_delta_product a a' b b' A B D E
  (ha : magnitude a' <= A) (hb : magnitude b <= B)
  (da : delta a a' <= D) (db : delta b b' <= E) :
  delta (a * b)%int (a'*b')%int <= D * B + A * E.
Proof.
  unfold delta. rewrite directional_diff_mul.
  refine (leq_trans (magnitude_add _ _) _).
  rewrite 2 magnitude_mul.
  exact (nat_add_monotone (nat_mul_monotone da hb) (nat_mul_monotone ha db)).
Qed.

Local Ltac quaternion_fact h :=
  first [exact (h Q0) | exact (h Q1) | exact (h Q2) | exact (h Q3)].

Local Ltac quaternion_sum_bound A B D E hx hy dx dy u v :=
  lazymatch u with
  | @plus _ _ ?a ?b =>
    lazymatch v with @plus _ _ ?c ?d =>
      let p := quaternion_sum_bound A B D E hx hy dx dy a c in
      let q := quaternion_sum_bound A B D E hx hy dx dy b d in
      constr:(directional_delta_plus a c b d _ _ p q)
    end
  | @negate _ _ ?a =>
    lazymatch v with @negate _ _ ?b =>
      let p := quaternion_sum_bound A B D E hx hy dx dy a b in
      constr:(transport (fun z => z <= _) (directional_delta_neg a b)^ p)
    end
  | @mult _ _ ?a ?b =>
    lazymatch v with @mult _ _ ?c ?d =>
      let p := constr:(ltac:(apply (directional_delta_product a c b d A B D E);
        first [quaternion_fact hx | quaternion_fact hy |
               quaternion_fact dx | quaternion_fact dy])
        : delta u v <= D * B + A * E) in p
    end
  end.

(** Unlike [product_variation], this bound permits different radii and
    arbitrary coordinate errors.  It can therefore be composed. *)
Theorem quaternion_product_lipschitz A B D E (x x' y y' : H4)
  (hx : quaternion_cube A x') (hy : quaternion_cube B y)
  (dx : quaternion_near D x x') (dy : quaternion_near E y y') :
  quaternion_near (4 * (D * B + A * E)) (qm x y) (qm x' y').
Proof.
  intro i. destruct i;
  cbv beta iota zeta delta [quaternion_coordinate qproduct re qi qj qk];
  lazymatch goal with |- delta ?u ?v <= _ =>
    let p := quaternion_sum_bound A B D E hx hy dx dy u v in
    refine (transport (fun t => delta u v <= t) _ p)
  end;
  cbn [nat_mul]; rewrite ?nat_add_zero_r;
  repeat rewrite nat_add_assoc; reflexivity.
Qed.

Local Ltac quaternion_abs_bound N M hx hy t :=
  lazymatch t with
  | @plus _ _ ?a ?b =>
    let p := quaternion_abs_bound N M hx hy a in
    let q := quaternion_abs_bound N M hx hy b in
    constr:(leq_trans (magnitude_add a b) (nat_add_monotone p q))
  | @negate _ _ ?a =>
    let p := quaternion_abs_bound N M hx hy a in
    constr:(transport (fun z => z <= _) (magnitude_neg a)^ p)
  | @mult _ _ ?a ?b =>
    let p := constr:(ltac:(rewrite magnitude_mul; apply nat_mul_monotone;
      first [quaternion_fact hx | quaternion_fact hy])
      : magnitude t <= N * M) in p
  end.

Theorem quaternion_product_cube N M (x y : H4)
  (hx : quaternion_cube N x) (hy : quaternion_cube M y) :
  quaternion_cube (4 * (N * M)) (qm x y).
Proof.
  intro i. destruct i;
  cbv beta iota zeta delta [quaternion_coordinate qproduct re qi qj qk];
  lazymatch goal with |- magnitude ?u <= _ =>
    let p := quaternion_abs_bound N M hx hy u in
    refine (transport (fun t => magnitude u <= t) _ p)
  end;
  cbn [nat_mul]; rewrite ?nat_add_zero_r;
  repeat rewrite nat_add_assoc; reflexivity.
Qed.

Lemma quaternion_binary_error N : 4 * (1 * N + N * 1) = 8 * N.
Proof.
  rewrite nat_mul_one_l, nat_mul_one_r.
  cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

Lemma quaternion_ternary_error N :
  4 * ((8 * N) * N + (4 * (N * N)) * 1) = 48 * (N * N).
Proof.
  rewrite nat_mul_one_r, <- nat_mul_assoc.
  cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

Theorem quaternion_ternary_variation N (x x' y y' z z' : H4)
  (hx' : quaternion_cube N x')
  (hy : quaternion_cube N y) (hy' : quaternion_cube N y')
  (hz : quaternion_cube N z)
  (dx : quaternion_near 1 x x') (dy : quaternion_near 1 y y')
  (dz : quaternion_near 1 z z') :
  quaternion_near (48 * (N * N)) (qm (qm x y) z) (qm (qm x' y') z').
Proof.
  refine (transport (fun d => quaternion_near d _ _)
    (quaternion_ternary_error N) _).
  refine (quaternion_product_lipschitz (4 * (N * N)) N (8 * N) 1 _ _ _ _
    (quaternion_product_cube N N x' y' hx' hy') hz _ dz).
  exact (transport (fun d => quaternion_near d _ _) (quaternion_binary_error N)
    (quaternion_product_lipschitz N N 1 1 x x' y y' hx' hy dx dy)).
Qed.

(** The threshold is deliberately a parameter: the lower norm certificate
    can be reused with non-unit cells or with an alternative error bound. *)
Theorem quaternion_ternary_margin N t (x y z : H4) ix iy iz
  (bx : N <= magnitude (quaternion_coordinate x ix))
  (by_ : N <= magnitude (quaternion_coordinate y iy))
  (bz : N <= magnitude (quaternion_coordinate z iz))
  (gap : 4 * sq t < sq (sq N) * sq N) :
  {i : QuaternionAxis & t < magnitude (quaternion_coordinate (qm (qm x y) z) i)}.
Proof.
  destruct (quaternion_test_axes
    (fun i => magnitude (quaternion_coordinate (qm (qm x y) z) i)) t)
    as [choice|small].
  - exact choice.
  - apply Empty_rec. apply (lt_irrefl (4 * sq t)).
    apply (lt_lt_leq_trans gap).
    refine (leq_trans _ (quaternion_energy_upper _ _ small)).
    rewrite 2 quaternion_energy_product.
    apply nat_mul_monotone.
    + apply nat_mul_monotone.
      * exact (leq_trans (nat_mul_monotone bx bx) (quaternion_coordinate_lower _ ix)).
      * exact (leq_trans (nat_mul_monotone by_ by_) (quaternion_coordinate_lower _ iy)).
    + exact (leq_trans (nat_mul_monotone bz bz) (quaternion_coordinate_lower _ iz)).
Defined.

Local Lemma directional_sq_scale n m : sq (n * m) = sq n * sq m.
Proof.
  unfold sq.
  rewrite <- (nat_mul_assoc n m (n * m)), (nat_mul_assoc m n m),
    (nat_mul_comm m n), <- (nat_mul_assoc n m m).
  apply nat_mul_assoc.
Qed.

Lemma quaternion_ternary_gap N (wide : 96 < N) :
  4 * sq (48 * sq N) < sq (sq N) * sq N.
Proof.
  rewrite directional_sq_scale, (nat_mul_assoc 4 (sq 48) (sq (sq N))).
  rewrite (nat_mul_comm (sq (sq N)) (sq N)).
  apply (nat_mul_r_strictly_monotone (l:=0) (sq (sq N))).
  - assert (positive : 0 < N) by exact (leq_trans (_ : 1 <= 97) wide).
    pose (square_positive := nat_mul_strictly_monotone positive positive).
    exact (nat_mul_strictly_monotone square_positive square_positive).
  - change (4 * sq 48) with (sq 2 * sq 48).
    rewrite <- directional_sq_scale.
    exact (nat_mul_strictly_monotone wide wide).
Qed.

(** A single output coordinate has one strict sign for every triple in
    a product of unit cells around the chosen boundary vertices. *)
Theorem quaternion_ternary_signed_chart N (wide : 96 < N)
  (x y z : H4) ix iy iz
  (hy : quaternion_cube N y) (hz : quaternion_cube N z)
  (bx : N <= magnitude (quaternion_coordinate x ix))
  (by_ : N <= magnitude (quaternion_coordinate y iy))
  (bz : N <= magnitude (quaternion_coordinate z iz)) :
  {i : QuaternionAxis & {b : Bool & forall x' y' z',
    quaternion_cube N x' -> quaternion_cube N y' ->
    quaternion_near 1 x x' -> quaternion_near 1 y y' -> quaternion_near 1 z z' ->
    has_sign b (quaternion_coordinate (qm (qm x' y') z') i)}}.
Proof.
  destruct (quaternion_ternary_margin N (48 * sq N) x y z ix iy iz
    bx by_ bz (quaternion_ternary_gap N wide)) as [i big].
  exists i, (positive_sign (quaternion_coordinate (qm (qm x y) z) i)).
  intros x' y' z' hx' hy' dx dy dz.
  exact (margin_keeps_sign _ _ _ big
    (quaternion_ternary_variation N x x' y y' z z' hx' hy hy' hz dx dy dz i)).
Defined.

Definition quaternion_ternary_signed_chart128 :=
  quaternion_ternary_signed_chart 128 (_ : 96 < 128).

Print Assumptions quaternion_product_lipschitz.
Print Assumptions quaternion_ternary_signed_chart128.
