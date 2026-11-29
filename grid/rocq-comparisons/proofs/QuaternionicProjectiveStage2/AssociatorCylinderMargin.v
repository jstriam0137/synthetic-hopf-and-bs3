(** Lower norm margins for the original-carrier interpolation cylinder.
    The two intermediate summands have the same strict coordinate sign,
    so their magnitudes add; no cancellation estimate is needed. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.PinnedRectangles
  Geometry.ActiveGrid Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalChart.
Require Import QuaternionicProjectiveStage2.AssociatorFineChart.
Require Import QuaternionicProjectiveStage2.AssociatorInterpolation.
Require Import QuaternionicProjectiveStage2.AssociatorCylinderBounds.
Require Import QuaternionicProjectiveStage2.AssociatorRefinedBinary.
Require Import QuaternionicProjectiveStage2.AssociatorTernaryGrid.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Lemma signed_homogeneous_magnitude b a c (x y : Int)
  (hx : has_sign b x) (hy : has_sign b y) :
  magnitude (int_of_nat a * x + int_of_nat c * y)%int =
  a * magnitude x + c * magnitude y.
Proof.
  destruct b, x as [n| |n], y as [m| |m];
    try exact (Empty_rec hx); try exact (Empty_rec hy).
  - change (posS n) with (int_of_nat (S n)).
    change (posS m) with (int_of_nat (S m)).
    rewrite !int_nat_mul, int_nat_add, !magnitude_nat. reflexivity.
  - change (negS n) with (-(int_of_nat (S n)))%int.
    change (negS m) with (-(int_of_nat (S m)))%int.
    rewrite !int_mul_neg_r, <- int_neg_add, !int_nat_mul, int_nat_add,
      !magnitude_neg, !magnitude_nat. reflexivity.
Qed.

Lemma signed_homogeneous_lower b a c M (x y : Int)
  (hx : has_sign b x) (hy : has_sign b y)
  (lx : M <= magnitude x) (ly : M <= magnitude y) :
  (a + c) * M <= magnitude (int_of_nat a * x + int_of_nat c * y)%int.
Proof.
  rewrite (signed_homogeneous_magnitude b a c x y hx hy), nat_dist_r.
  exact (nat_add_monotone (nat_mul_l_monotone a lx) (nat_mul_l_monotone c ly)).
Qed.

Lemma signed_positive_natural_scale b N (positive : 0 < N) (x : Int)
  (h : has_sign b x) : has_sign b (int_of_nat N * x)%int.
Proof.
  destruct N as [|N].
  - exact (Empty_rec (not_lt_zero_r _ positive)).
  - exact (sign_closed_under_positive_scale b N x h).
Qed.

Theorem quaternion_cylinder_inner_margin N (large : 256 <= N) a b
  (balance : a + b = N) (x y u : H4) i sign
  (polynomial_sign : has_sign sign (quaternion_coordinate (qm x y) i))
  (representative_sign : has_sign sign (quaternion_coordinate u i))
  (polynomial_lower : 256 * N <= magnitude (quaternion_coordinate (qm x y) i))
  (representative_lower : N <= magnitude (quaternion_coordinate u i)) :
  256 * sq N <= magnitude (quaternion_coordinate (quaternion_cylinder_inner N a b x y u) i).
Proof.
  assert (positive : 0 < N) by exact (leq_trans (_ : 1 <= 256) large).
  assert (scaled_sign : has_sign sign
    (int_of_nat N * quaternion_coordinate u i)%int).
  { exact (signed_positive_natural_scale sign N positive _ representative_sign). }
  assert (scaled_lower : 256 * N <= magnitude
    (int_of_nat N * quaternion_coordinate u i)%int).
  { rewrite magnitude_mul, magnitude_nat.
    exact (leq_trans (nat_mul_r_monotone N large)
      (nat_mul_l_monotone N representative_lower)). }
  unfold quaternion_cylinder_inner.
  rewrite quaternion_add_coordinate, !quaternion_coordinate_scale.
  pose (lower := signed_homogeneous_lower sign a b (256 * N) _ _
    polynomial_sign scaled_sign polynomial_lower scaled_lower).
  rewrite balance, (nat_mul_assoc N 256 N), (nat_mul_comm N 256),
    <- (nat_mul_assoc 256 N N) in lower.
  exact lower.
Qed.

(** A refined representative of an old output rectangle need only retain
    each coordinate facet enforced by that rectangle.  The following
    certificate separates this exact geometric obligation from the
    numerical cylinder estimate. *)
Local Opaque quaternion_cylinder_signed_chart quaternion_cylinder_inner
  quaternion_cube_power quaternion_product_rectangular_margin.
Lemma refined_binary_lower_factor N : 16 * (16 * N) = 256 * N.
Proof. rewrite nat_mul_assoc. reflexivity. Qed.
Local Opaque nat_mul sq.
Definition QuaternionRefinedRepresentative (p q : grid_cell 8) (u : H4) :=
  forall i b, cell_sign p q (quaternion_grid_axis i) b ->
    (has_sign b (quaternion_coordinate u i) *
     (1024 <= magnitude (quaternion_coordinate u i)))%type.

Definition quaternion_original_rectangle_cylinder_chart (p q : grid_cell 8)
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q)
  a b (balance : a + b = 1024) (x y u z : H4)
  (hx : quaternion_cube 1024 x) (hy : quaternion_cube 1024 y)
  (hu : quaternion_cube 1024 u) (hz : quaternion_cube 1024 z)
  (near_x : quaternion_near 16 (refine_quaternion16 (fst (vertex_oct (lower_corner p)))) x)
  (near_y : quaternion_near 16 (refine_quaternion16 (fst (vertex_oct (lower_corner q)))) y)
  (representative : QuaternionRefinedRepresentative p q u)
  iz (outer_margin : 1024 <= magnitude (quaternion_coordinate z iz)) :
  {i : QuaternionAxis & {sign : Bool & forall a' b' x' y' u' z',
    a' <= 1024 -> b' <= 1024 -> quaternion_cube 1024 x' -> quaternion_cube 1024 y' ->
    quaternion_cube 1024 u' -> delta (int_of_nat a) (int_of_nat a') <= 1 ->
    delta (int_of_nat b) (int_of_nat b') <= 1 ->
    quaternion_near 1 x x' -> quaternion_near 1 y y' ->
    quaternion_near 1 u u' -> quaternion_near 1 z z' ->
    has_sign sign (quaternion_coordinate
      (qm (quaternion_cylinder_inner 1024 a' b' x' y' u') z') i)}}.
Proof.
  destruct (quaternion_refined_binary_grid_chart p q hp hq wp wq) as [i [sign [old_sign good]]].
  destruct (good x y hx near_x near_y) as [polynomial_sign polynomial_lower].
  destruct (representative i sign old_sign) as [representative_sign representative_lower].
  pose (inner_margin := quaternion_cylinder_inner_margin 1024 (leq_add_r 256 768) a b balance x y u i sign
    polynomial_sign representative_sign
    (transport (fun k => k <= magnitude (quaternion_coordinate (qm x y) i))
      (refined_binary_lower_factor 1024) (leq_lt polynomial_lower)) representative_lower).
  exact (quaternion_cylinder_signed_chart 1024 (leq_succ (leq_zero_l 1023)) a b x y u z i iz
    hx hy hu hz inner_margin outer_margin).
Defined.

Print Assumptions quaternion_cylinder_inner_margin.
Print Assumptions quaternion_original_rectangle_cylinder_chart.
