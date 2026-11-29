(** Quantitative sign control for the interpolation cylinder

       (a * (x * y) + b * N * u) * z.

    All four spatial inputs have coordinate radius N.  Coefficients a,b
    lie in [0,N], and a parameter cell changes each input coordinate and
    each coefficient by at most one.  The outside product then changes
    by at most 76 * N^3 in each coordinate.

    If the intermediate vector has one coordinate of magnitude at least
    256 * N^2 and z has a coordinate of magnitude N, the norm identity
    produces a single signed output chart on the whole parameter cell.
    This is the numerical certificate needed by a cylinder carrier; it
    does not construct or compare the corresponding coherent sections. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars
  Algebra.OctonionNorm Geometry.Cells.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalChart.
Require Import QuaternionicProjectiveStage2.AssociatorFineChart.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).
Local Notation qa := (qadd R).
Local Notation qs := (qscale R).

Definition quaternion_cube_power N := N * (N * N).

Local Lemma cylinder_diff_mul a b c d :
  (a * b-c * d = (a-c) * b + c * (b-d))%int.
Proof.
  cbv beta. rewrite int_dist_r, int_dist_l, int_mul_neg_l, int_mul_neg_r.
  rewrite (int_add_assoc (a * b-c * b)%int (c * b)%int (-(c * d))%int),
    <- (int_add_assoc (a * b)%int (-(c * b))%int (c * b)%int),
    int_add_neg_l, int_add_0_r. reflexivity.
Qed.

Local Lemma cylinder_diff_add a b c d :
  ((a + b)-(c + d) = (a-c) + (b-d))%int.
Proof.
  cbv beta. rewrite int_neg_add.
  rewrite (int_add_assoc (a + b)%int (-c)%int (-d)%int),
    (int_add_assoc (a-c)%int b (-d)%int).
  rewrite <- (int_add_assoc a b (-c)%int), <- (int_add_assoc a (-c)%int b).
  rewrite (int_add_comm b (-c)%int). reflexivity.
Qed.

Local Lemma cylinder_delta_product a a' b b' A B D E
  (ha : magnitude a' <= A) (hb : magnitude b <= B)
  (da : delta a a' <= D) (db : delta b b' <= E) :
  delta (a * b)%int (a'*b')%int <= D * B + A * E.
Proof.
  unfold delta. rewrite cylinder_diff_mul.
  refine (leq_trans (magnitude_add _ _) _). rewrite 2 magnitude_mul.
  exact (nat_add_monotone (nat_mul_monotone da hb) (nat_mul_monotone ha db)).
Qed.

Local Lemma cylinder_delta_self (x : Int) : delta x x <= 0.
Proof. unfold delta. rewrite int_add_neg_r. exact _. Qed.

Definition quaternion_scale_cube S A (s : Int) (x : H4)
  (hs : magnitude s <= S) (hx : quaternion_cube A x) :
  quaternion_cube (S * A) (qs s x).
Proof.
  intro i. rewrite quaternion_coordinate_scale, magnitude_mul.
  exact (nat_mul_monotone hs (hx i)).
Defined.

Definition quaternion_scale_near S A D E (s s' : Int) (x x' : H4)
  (hs : magnitude s' <= S) (hx : quaternion_cube A x)
  (ds : delta s s' <= D) (dx : quaternion_near E x x') :
  quaternion_near (D * A + S * E) (qs s x) (qs s' x').
Proof.
  intro i. rewrite 2 quaternion_coordinate_scale.
  exact (cylinder_delta_product _ _ _ _ S A D E hs (hx i) ds (dx i)).
Defined.

Definition quaternion_fixed_scale_near N D A (x x' : H4)
  (hx : quaternion_cube A x) (dx : quaternion_near D x x') :
  quaternion_near (N * D) (qs (int_of_nat N) x) (qs (int_of_nat N) x').
Proof.
  exact (quaternion_scale_near N A 0 D _ _ x x'
    (transport (fun k => k <= N) (magnitude_nat N)^ (leq_refl N)) hx
    (cylinder_delta_self _) dx).
Defined.

Definition quaternion_sum_cube A B (x y : H4)
  (hx : quaternion_cube A x) (hy : quaternion_cube B y) :
  quaternion_cube (A + B) (qa x y).
Proof.
  intro i. rewrite quaternion_add_coordinate.
  exact (leq_trans (magnitude_add _ _) (nat_add_monotone (hx i) (hy i))).
Defined.

Definition quaternion_sum_near D E (x x' y y' : H4)
  (dx : quaternion_near D x x') (dy : quaternion_near E y y') :
  quaternion_near (D + E) (qa x y) (qa x' y').
Proof.
  intro i. rewrite 2 quaternion_add_coordinate.
  unfold delta. rewrite cylinder_diff_add.
  exact (leq_trans (magnitude_add _ _) (nat_add_monotone (dx i) (dy i))).
Defined.

Definition quaternion_cylinder_inner N a b (x y u : H4) :=
  qa (qs (int_of_nat a) (qm x y))
     (qs (int_of_nat b) (qs (int_of_nat N) u)).

Local Lemma cylinder_scalar_swap a n x : n * (a * x) = a * (n * x).
Proof.
  rewrite (nat_mul_assoc n a x), (nat_mul_comm n a).
  symmetry. apply nat_mul_assoc.
Qed.

Local Lemma cylinder_inner_radius N :
  N * (4 * (N * N)) + N * (N * N) = 5 * quaternion_cube_power N.
Proof.
  rewrite (cylinder_scalar_swap 4 N (N * N)). unfold quaternion_cube_power.
  cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

Local Lemma cylinder_inner_error N :
  (1 * (4 * (N * N)) + N * (8 * N)) + (1 * (N * N) + N * N) = 14 * (N * N).
Proof.
  rewrite !nat_mul_one_l, (cylinder_scalar_swap 8 N N).
  cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

Local Lemma cylinder_outer_error N :
  4 * ((14 * (N * N)) * N + (5 * quaternion_cube_power N) * 1) = 76 * quaternion_cube_power N.
Proof.
  rewrite nat_mul_one_r, <- (nat_mul_assoc 14 (N * N) N), <- (nat_mul_assoc N N N).
  unfold quaternion_cube_power. cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

Definition quaternion_cylinder_inner_cube N a b (x y u : H4)
  (ha : a <= N) (hb : b <= N) (hx : quaternion_cube N x)
  (hy : quaternion_cube N y) (hu : quaternion_cube N u) :
  quaternion_cube (5 * quaternion_cube_power N) (quaternion_cylinder_inner N a b x y u).
Proof.
  refine (transport (fun d => quaternion_cube d _) (cylinder_inner_radius N) _).
  refine (quaternion_sum_cube _ _ _ _ _ _).
  - apply quaternion_scale_cube.
    + rewrite magnitude_nat. exact ha.
    + exact (quaternion_product_cube N N x y hx hy).
  - apply quaternion_scale_cube.
    + rewrite magnitude_nat. exact hb.
    + apply quaternion_scale_cube; [rewrite magnitude_nat; exact (leq_refl N)|exact hu].
Defined.

Theorem quaternion_cylinder_inner_variation N a a' b b' (x x' y y' u u' : H4)
  (ha' : a' <= N) (hb' : b' <= N)
  (hx : quaternion_cube N x) (hx' : quaternion_cube N x')
  (hy : quaternion_cube N y) (hu : quaternion_cube N u)
  (da : delta (int_of_nat a) (int_of_nat a') <= 1)
  (db : delta (int_of_nat b) (int_of_nat b') <= 1)
  (dx : quaternion_near 1 x x') (dy : quaternion_near 1 y y')
  (du : quaternion_near 1 u u') :
  quaternion_near (14 * (N * N))
    (quaternion_cylinder_inner N a b x y u)
    (quaternion_cylinder_inner N a' b' x' y' u').
Proof.
  refine (transport (fun d => quaternion_near d _ _) (cylinder_inner_error N) _).
  refine (quaternion_sum_near _ _ _ _ _ _ _ _).
  - apply quaternion_scale_near.
    + rewrite magnitude_nat. exact ha'.
    + exact (quaternion_product_cube N N x y hx hy).
    + exact da.
    + exact (transport (fun d => quaternion_near d _ _) (quaternion_binary_error N)
        (quaternion_product_lipschitz N N 1 1 x x' y y' hx' hy dx dy)).
  - apply quaternion_scale_near.
    + rewrite magnitude_nat. exact hb'.
    + apply quaternion_scale_cube; [rewrite magnitude_nat; exact (leq_refl N)|exact hu].
    + exact db.
    + exact (transport (fun d => quaternion_near d _ _) (nat_mul_one_r N)
        (quaternion_fixed_scale_near N 1 N u u' hu du)).
Qed.

Theorem quaternion_cylinder_variation N a a' b b' (x x' y y' u u' z z' : H4)
  (ha' : a' <= N) (hb' : b' <= N)
  (hx : quaternion_cube N x) (hx' : quaternion_cube N x')
  (hy : quaternion_cube N y) (hy' : quaternion_cube N y')
  (hu : quaternion_cube N u) (hu' : quaternion_cube N u')
  (hz : quaternion_cube N z)
  (da : delta (int_of_nat a) (int_of_nat a') <= 1)
  (db : delta (int_of_nat b) (int_of_nat b') <= 1)
  (dx : quaternion_near 1 x x') (dy : quaternion_near 1 y y')
  (du : quaternion_near 1 u u') (dz : quaternion_near 1 z z') :
  quaternion_near (76 * quaternion_cube_power N)
    (qm (quaternion_cylinder_inner N a b x y u) z)
    (qm (quaternion_cylinder_inner N a' b' x' y' u') z').
Proof.
  refine (transport (fun d => quaternion_near d _ _) (cylinder_outer_error N) _).
  refine (quaternion_product_lipschitz (5 * quaternion_cube_power N) N (14 * (N * N)) 1
    _ _ z z' (quaternion_cylinder_inner_cube N a' b' x' y' u' ha' hb' hx' hy' hu') hz _ dz).
  exact (quaternion_cylinder_inner_variation N a a' b b' x x' y y' u u'
    ha' hb' hx hx' hy hu da db dx dy du).
Qed.

Local Definition cylinder_test_axes (f : QuaternionAxis -> nat) t :
  {i : QuaternionAxis & t < f i} + (forall i, f i <= t).
Proof.
  destruct (leq_dichotomy (f Q0) t) as [h0|h0]; [|exact (inl (Q0;h0))].
  destruct (leq_dichotomy (f Q1) t) as [h1|h1]; [|exact (inl (Q1;h1))].
  destruct (leq_dichotomy (f Q2) t) as [h2|h2]; [|exact (inl (Q2;h2))].
  destruct (leq_dichotomy (f Q3) t) as [h3|h3]; [|exact (inl (Q3;h3))].
  right. intros []; assumption.
Defined.

Definition quaternion_product_rectangular_margin A B t (x y : H4) ix iy
  (hx : A <= magnitude (quaternion_coordinate x ix))
  (hy : B <= magnitude (quaternion_coordinate y iy))
  (gap : 4 * sq t < sq A * sq B) :
  {i : QuaternionAxis & t < magnitude (quaternion_coordinate (qm x y) i)}.
Proof.
  destruct (cylinder_test_axes (fun i => magnitude (quaternion_coordinate (qm x y) i)) t)
    as [choice|small]; [exact choice|].
  apply Empty_rec. apply (lt_irrefl (4 * sq t)). apply (lt_lt_leq_trans gap).
  refine (leq_trans _ (quaternion_energy_upper _ _ small)).
  rewrite quaternion_energy_product. apply nat_mul_monotone.
  - exact (leq_trans (nat_mul_monotone hx hx) (quaternion_coordinate_lower x ix)).
  - exact (leq_trans (nat_mul_monotone hy hy) (quaternion_coordinate_lower y iy)).
Defined.

Local Lemma cylinder_sq_scale n m : sq (n * m) = sq n * sq m.
Proof.
  unfold sq.
  rewrite <- (nat_mul_assoc n m (n * m)), (nat_mul_assoc m n m),
    (nat_mul_comm m n), <- (nat_mul_assoc n m m).
  apply nat_mul_assoc.
Qed.

Lemma quaternion_cylinder_margin_gap N (positive : 0 < N) :
  4 * sq (76 * quaternion_cube_power N) < sq (256 * sq N) * sq N.
Proof.
  rewrite (cylinder_sq_scale 76 (quaternion_cube_power N)),
    (nat_mul_assoc 4 (sq 76) (sq (quaternion_cube_power N))),
    (cylinder_sq_scale 256 (sq N)),
    <- (nat_mul_assoc (sq 256) (sq (sq N)) (sq N)),
    (nat_mul_comm (sq (sq N)) (sq N)), <- (cylinder_sq_scale N (sq N)).
  apply (nat_mul_r_strictly_monotone (l:=0) (sq (quaternion_cube_power N))).
  - pose (square_positive := nat_mul_strictly_monotone positive positive).
    pose (cube_positive := nat_mul_strictly_monotone positive square_positive).
    exact (nat_mul_strictly_monotone cube_positive cube_positive).
  - change (4 * sq 76) with (sq 2 * sq 76). rewrite <- cylinder_sq_scale.
    exact (nat_mul_strictly_monotone (_ : 152 < 256) (_ : 152 < 256)).
Qed.

Theorem quaternion_cylinder_signed_chart N (positive : 0 < N) a b (x y u z : H4) ix iz
  (hx : quaternion_cube N x) (hy : quaternion_cube N y)
  (hu : quaternion_cube N u) (hz : quaternion_cube N z)
  (inner_margin : 256 * sq N <= magnitude
    (quaternion_coordinate (quaternion_cylinder_inner N a b x y u) ix))
  (outer_margin : N <= magnitude (quaternion_coordinate z iz)) :
  {i : QuaternionAxis & {sign : Bool & forall a' b' x' y' u' z',
    a' <= N -> b' <= N -> quaternion_cube N x' -> quaternion_cube N y' ->
    quaternion_cube N u' -> delta (int_of_nat a) (int_of_nat a') <= 1 ->
    delta (int_of_nat b) (int_of_nat b') <= 1 ->
    quaternion_near 1 x x' -> quaternion_near 1 y y' ->
    quaternion_near 1 u u' -> quaternion_near 1 z z' ->
    has_sign sign (quaternion_coordinate
      (qm (quaternion_cylinder_inner N a' b' x' y' u') z') i)}}.
Proof.
  destruct (quaternion_product_rectangular_margin (256 * sq N) N
    (76 * quaternion_cube_power N) (quaternion_cylinder_inner N a b x y u) z ix iz
    inner_margin outer_margin (quaternion_cylinder_margin_gap N positive)) as [i big].
  exists i, (positive_sign (quaternion_coordinate (qm (quaternion_cylinder_inner N a b x y u) z) i)).
  intros a' b' x' y' u' z' ha' hb' hx' hy' hu' da db dx dy du dz.
  exact (margin_keeps_sign _ _ _ big
    (quaternion_cylinder_variation N a a' b b' x x' y y' u u' z z'
      ha' hb' hx hx' hy hy' hu hu' hz da db dx dy du dz i)).
Defined.

Print Assumptions quaternion_cylinder_variation.
Print Assumptions quaternion_cylinder_signed_chart.
