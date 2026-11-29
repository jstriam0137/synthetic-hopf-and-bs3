(** A robust binary sign extends to the sixteenfold subdivision of an
    original radius-64 quaternion cell.  The selected sign is still one
    of the signs enforced by the original binary output rectangle.

    The refined product coordinate has magnitude > 16 * 16 * 1024 = 262144.
    This is the lower bound used in the interpolation cylinder. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.PinnedRectangles
  Geometry.ActiveGrid Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra.
Require Import QuaternionicAssociativity.FiniteQuaternionCoordinates.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalChart.
Require Import QuaternionicProjectiveStage2.AssociatorCylinderBounds.
Require Import QuaternionicProjectiveStage2.AssociatorTernaryGrid.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).
Local Notation qs := (qscale R).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Local Lemma binary_sq_scale n m : sq (n * m) = sq n * sq m.
Proof.
  unfold sq.
  rewrite <- (nat_mul_assoc n m (n * m)), (nat_mul_assoc m n m),
    (nat_mul_comm m n), <- (nat_mul_assoc n m m).
  apply nat_mul_assoc.
Qed.

Lemma quaternion_robust_binary_gap N D (wide : 48 * D < N) :
  4 * sq (24 * (D * N)) < sq (sq N).
Proof.
  rewrite (binary_sq_scale 24 (D * N)), (binary_sq_scale D N),
    (nat_mul_assoc 4 (sq 24) (sq D * sq N)),
    (nat_mul_assoc (4 * sq 24) (sq D) (sq N)).
  change (4 * sq 24) with (sq 2 * sq 24).
  rewrite <- (binary_sq_scale 2 24), <- (binary_sq_scale 48 D).
  apply (nat_mul_r_strictly_monotone (l:=0) (sq N)).
  - assert (positive : 0 < N) by exact (leq_trans (leq_succ (leq_zero_l _)) wide).
    exact (nat_mul_strictly_monotone positive positive).
  - exact (nat_mul_strictly_monotone wide wide).
Qed.

Local Lemma binary_error N D : 4 * (D * N + N * D) = 8 * (D * N).
Proof.
  rewrite (nat_mul_comm N D). cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

Local Lemma binary_margin_split N D : 8 * (D * N) + 16 * (D * N) = 24 * (D * N).
Proof.
  cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

Lemma magnitude_bounded_by_difference (x y : Int) :
  magnitude x <= delta x y + magnitude y.
Proof.
  pose (h := magnitude_add (x-y)%int y).
  rewrite <- int_add_assoc, int_add_neg_l, int_add_0_r in h.
  exact h.
Qed.

Definition margin_keeps_magnitude U V (x y : Int)
  (big : U + V < magnitude x) (near : delta x y <= U) : V < magnitude y.
Proof.
  destruct (leq_dichotomy (magnitude y) V) as [small|large]; [|exact large].
  exact (Empty_rec (lt_irrefl (U + V)
    (lt_lt_leq_trans big (leq_trans (magnitude_bounded_by_difference x y)
      (nat_add_monotone near small))))).
Defined.

Definition quaternion_robust_binary_chart N D (wide : 48 * D < N)
  (x y : H4) ix iy (hy : quaternion_cube N y)
  (bx : N <= magnitude (quaternion_coordinate x ix))
  (by_ : N <= magnitude (quaternion_coordinate y iy)) :
  {i : QuaternionAxis & {b : Bool & forall x' y',
    quaternion_cube N x' -> quaternion_near D x x' -> quaternion_near D y y' ->
    (has_sign b (quaternion_coordinate (qm x' y') i) *
     (16 * (D * N) < magnitude (quaternion_coordinate (qm x' y') i)))%type}}.
Proof.
  destruct (quaternion_product_rectangular_margin N N (24 * (D * N)) x y ix iy
    bx by_ (quaternion_robust_binary_gap N D wide)) as [i big].
  exists i, (positive_sign (quaternion_coordinate (qm x y) i)).
  intros x' y' hx' dx dy.
  pose (near := transport (fun d => quaternion_near d _ _) (binary_error N D)
    (quaternion_product_lipschitz N N D D x x' y y' hx' hy dx dy)).
  split.
  - exact (margin_keeps_sign _ _ _ big
      (leq_trans (near i) (nat_mul_r_monotone (D * N) (_ : 8 <= 24)))).
  - refine (margin_keeps_magnitude (8 * (D * N)) (16 * (D * N)) _ _ _ (near i)).
    rewrite binary_margin_split. exact big.
Defined.

Lemma quaternion_scaled_product_sign k b (x y : H4) i :
  has_sign b (quaternion_coordinate
    (qm (qs (int_of_nat (S k)) x) (qs (int_of_nat (S k)) y)) i) =
  has_sign b (quaternion_coordinate (qm x y) i).
Proof.
  rewrite qproduct_scale_l, qproduct_scale_r.
  rewrite quaternion_scale_preserves_sign. apply quaternion_scale_preserves_sign.
Qed.

Definition refine_quaternion16 (x : H4) := qs (int_of_nat 16) x.

Definition refine_quaternion16_cube x (hx : quaternion_cube 64 x) :
  quaternion_cube 1024 (refine_quaternion16 x) :=
  quaternion_scale_cube 16 64 _ x
    (transport (fun k => k <= 16) (magnitude_nat 16)^ (leq_refl 16)) hx.

Definition refine_quaternion16_near x y (hx : quaternion_cube 64 x)
  (h : quaternion_near 1 x y) :
  quaternion_near 16 (refine_quaternion16 x) (refine_quaternion16 y).
Proof.
  exact (transport (fun d => quaternion_near d _ _) (nat_mul_one_r 16)
    (quaternion_fixed_scale_near 16 1 64 x y hx h)).
Defined.

Definition refine_quaternion16_wall x i
  (h : 64 <= magnitude (quaternion_coordinate x i)) :
  1024 <= magnitude (quaternion_coordinate (refine_quaternion16 x) i).
Proof.
  rewrite quaternion_coordinate_scale, magnitude_mul, magnitude_nat.
  exact (nat_mul_l_monotone 16 h).
Defined.

Definition quaternion_refined_binary_grid_chart (p q : grid_cell 8)
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q) :
  {i : QuaternionAxis & {b : Bool &
    (cell_sign p q (quaternion_grid_axis i) b *
     (forall x y, quaternion_cube 1024 x ->
       quaternion_near 16 (refine_quaternion16 (fst (vertex_oct (lower_corner p)))) x ->
       quaternion_near 16 (refine_quaternion16 (fst (vertex_oct (lower_corner q)))) y ->
       (has_sign b (quaternion_coordinate (qm x y) i) *
        (16 * (16 * 1024) < magnitude (quaternion_coordinate (qm x y) i)))%type))%type}}.
Proof.
  destruct (quaternion_mesh_wall p hp wp) as [ix bx].
  destruct (quaternion_mesh_wall q hq wq) as [iy by_].
  pose (xp := fst (vertex_oct (lower_corner p))).
  pose (yq := fst (vertex_oct (lower_corner q))).
  pose (cx := quaternion_mesh_cube p hp _ (lower_is_vertex p)).
  pose (cy := quaternion_mesh_cube q hq _ (lower_is_vertex q)).
  destruct (quaternion_robust_binary_chart 1024 16 (_ : 48 * 16 < 1024)
    (refine_quaternion16 xp) (refine_quaternion16 yq) ix iy
    (refine_quaternion16_cube yq cy)
    (refine_quaternion16_wall xp ix bx) (refine_quaternion16_wall yq iy by_)) as [i [b good]].
  exists i, b. split; [|exact good].
  intros v w hv hw.
  pose (xv := fst (vertex_oct v)). pose (yw := fst (vertex_oct w)).
  pose (refined_sign := fst (good (refine_quaternion16 xv) (refine_quaternion16 yw)
    (refine_quaternion16_cube xv (quaternion_mesh_cube p hp v hv))
    (refine_quaternion16_near xp xv cx (quaternion_mesh_near p v hv))
    (refine_quaternion16_near yq yw cy (quaternion_mesh_near q w hw)))).
  rewrite <- quaternion_fst_coordinate,
    (supported_quaternion_product_fst _ _
      (quaternion_mesh_vertex_support p hp v hv) (quaternion_mesh_vertex_support q hq w hw)).
  exact (transport idmap (quaternion_scaled_product_sign 15 b xv yw i) refined_sign).
Defined.

Print Assumptions quaternion_robust_binary_chart.
Print Assumptions quaternion_refined_binary_grid_chart.
