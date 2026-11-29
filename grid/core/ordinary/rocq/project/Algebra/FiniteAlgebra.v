(** Coordinate closure and active signed outputs for the four finite algebras.
    All rows use cell_sign of the same eight-coordinate integer product. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int Classes.theory.rings.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm Geometry.Cells Geometry.GridBoxes Geometry.GridCharts
  Cochains.RegionCovers Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.ActiveGrid Geometry.ActiveSigns.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope type_scope.

Inductive HopfAlgebra := RealAlgebra | ComplexAlgebra | QuaternionAlgebra | OctonionAlgebra.
Definition algebra_dimension (a : HopfAlgebra) : nat :=
  match a with RealAlgebra => 0 | ComplexAlgebra => 1 | QuaternionAlgebra => 3 | OctonionAlgebra => 7 end.
Definition algebra_dimension_bound a : algebra_dimension a <= 7.
Proof. destruct a; exact _. Defined.
Definition algebra_axis a i :=
  grid_lookup 8 (FixedAxis 64) (active_input_pattern (algebra_dimension a)) (axis_index i).
Definition supported_coordinates a (v : octonion integer_ring) :=
  forall i, algebra_axis a i = FixedAxis 64 -> coord v i = Int.zero.

Ltac zero_axis h i :=
  let z := fresh in pose proof (h i idpath) as z;
  cbn [coord fst snd re qi qj qk] in z;
  match type of z with ?v = Int.zero => subst v end.

Definition supported_product a x y :
  supported_coordinates a x -> supported_coordinates a y ->
  supported_coordinates a (oct_product integer_ring x y).
Proof.
  intros hx hy.
  destruct x as [[x0 x1 x2 x3] [x4 x5 x6 x7]],
           y as [[y0 y1 y2 y3] [y4 y5 y6 y7]].
  destruct a.
  all: try (zero_axis hx R1); try (zero_axis hy R1);
       try (zero_axis hx R2); try (zero_axis hy R2);
       try (zero_axis hx R3); try (zero_axis hy R3);
       try (zero_axis hx R4); try (zero_axis hy R4);
       try (zero_axis hx R5); try (zero_axis hy R5);
       try (zero_axis hx R6); try (zero_axis hy R6);
       try (zero_axis hx R7); try (zero_axis hy R7).
  all: intros i off; destruct i; try discriminate off.
  all: cbv beta iota zeta delta [coord oct_product qproduct qadd qneg qstar fst snd re qi qj qk];
       repeat first [rewrite mult_0_l | rewrite mult_0_r | rewrite plus_0_l |
                     rewrite plus_0_r | rewrite negate_0]; reflexivity.
Qed.

Definition lookup_pattern_bounds top n (modes : GridAxisPattern n) p
  (h : in_box n p (pattern_box top n modes)) : forall k, k < n ->
  in_bounds (grid_lookup n (0,false) p k)
    (pattern_bounds top (grid_lookup n (FixedAxis 64) modes k)).
Proof.
  revert modes p h; induction n as [|n IH]; intros modes p h k bound.
  - exact (Empty_rec (lt_irrefl 0 (leq_trans (leq_succ (leq_zero_l k)) bound))).
  - destruct k as [|k]; [exact (fst h)|exact (IH _ _ (snd h) k (leq_pred' bound))].
Defined.

Definition cell_corner_support a p
  (box : in_box 8 p (pattern_box 127 8 (active_input_pattern (algebra_dimension a)))) :
  supported_coordinates a (vertex_oct (lower_corner p)).
Proof.
  intros i pinned. rewrite vertex_coord. unfold lower_corner.
  rewrite (component_lookup (0,false) p i).
  assert (bound : axis_index i < 8) by (destruct i; exact _).
  pose proof (lookup_pattern_bounds 127 8 _ _ box _ bound) as h.
  change (in_bounds (grid_lookup 8 (0,false) p (axis_index i))
    (pattern_bounds 127 (algebra_axis a i))) in h.
  rewrite pinned in h. destruct h as [lo hi].
  rewrite (leq_antisym (leq_trans (segment_bounds _) hi) lo).
  exact (int_add_neg_r _).
Defined.

Definition signed_axis_is_free a p (h : region_member (active_product_region (algebra_dimension a)) p)
  i b (sign : cell_sign (first_block 8 8 p) (second_block 8 8 p) i b) :
  algebra_axis a i = FreeAxis.
Proof.
  destruct (fst (join_blocks_membership 8 8 p _ _) (fst (fst h))) as [left right].
  pose (zeroes := supported_product a _ _ (cell_corner_support a _ left) (cell_corner_support a _ right)).
  pose (test := sign _ _ (lower_is_vertex _) (lower_is_vertex _)).
  assert (possible : (algebra_axis a i = FreeAxis) + (algebra_axis a i = FixedAxis 64))
    by (destruct a,i; first [left; reflexivity | right; reflexivity]).
  destruct possible as [ok|off]; [exact ok|].
  apply Empty_rec. pose proof (zeroes i off) as eq.
  unfold has_sign in test; rewrite eq in test. destruct b; exact test.
Defined.

Definition algebra_signed_cell a p (h : region_member (active_product_region (algebra_dimension a)) p) :
  {i : Axis & {b : Bool & (algebra_axis a i = FreeAxis) *
    cell_sign (first_block 8 8 p) (second_block 8 8 p) i b}}.
Proof.
  destruct (active_cell_chart _ p h) as [i [b sign]].
  exact (i; (b; (signed_axis_is_free a p h i b sign, sign))).
Defined.

