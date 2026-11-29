(** Exact interval arithmetic for the sixteenfold subdivision.
    Old coordinate nodes 0..128 become 0..2048 and are centered at1024.
    This file connects the quantitative cylinder certificates to actual
    scaled source cells and actual binary output rectangles. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core Spaces.Nat.Arithmetic.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.GridBlocks
  Geometry.PinnedRectangles Geometry.ActiveGrid Geometry.ActiveSigns
  Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors
  Cochains.RegionCovers Carriers.ArithmeticCarrier.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalChart.
Require Import QuaternionicProjectiveStage2.AssociatorRefinedBinary.
Require Import QuaternionicProjectiveStage2.AssociatorTernaryGrid.
Require Import QuaternionicProjectiveStage2.AssociatorCylinderMargin.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Definition refined_center (N k : nat) := (int_of_nat k-int_of_nat N)%int.

Lemma refined_delta_symmetric (x y : Int) : delta x y = delta y x.
Proof.
  unfold delta. cbv beta.
  refine (_ @ magnitude_neg _). apply ap.
  rewrite int_neg_add, int_neg_neg. apply int_add_comm.
Qed.

Lemma refined_center_delta N a b :
  delta (refined_center N a) (refined_center N b) = delta (int_of_nat a) (int_of_nat b).
Proof.
  unfold refined_center, delta. cbv beta. apply ap.
  rewrite int_neg_add, int_neg_neg,
    (int_add_comm (-(int_of_nat b))%int (int_of_nat N)),
    (int_add_assoc (int_of_nat a-int_of_nat N)%int (int_of_nat N) (-(int_of_nat b))%int),
    <- (int_add_assoc (int_of_nat a) (-(int_of_nat N))%int (int_of_nat N)),
    int_add_neg_l, int_add_0_r.
  reflexivity.
Qed.

Lemma refined_center_bound N k (h : k <= N + N) : magnitude (refined_center N k) <= N.
Proof.
  destruct (leq_dichotomy k N) as [small|large].
  - change (delta (int_of_nat k) (int_of_nat N) <= N).
    rewrite refined_delta_symmetric. unfold delta.
    rewrite int_nat_sub, magnitude_nat; [apply sub_less|exact small].
  - unfold refined_center. rewrite int_nat_sub, magnitude_nat; only 2: exact (leq_lt large).
    apply (leq_reflects_add_r N). rewrite (nat_add_sub_l_cancel (leq_lt large)).
    exact h.
Qed.

Lemma refined_center_near N lo v D (lower : lo <= v) (upper : v <= lo + D) :
  delta (refined_center N lo) (refined_center N v) <= D.
Proof.
  rewrite refined_center_delta, refined_delta_symmetric.
  unfold delta. rewrite int_nat_sub, magnitude_nat; only 2: exact lower.
  apply (leq_reflects_add_r lo). rewrite (nat_add_sub_l_cancel lower), (nat_add_comm D lo).
  exact upper.
Qed.

Definition sixteenfold_mesh_vertex (p : grid_cell 8) (v : Axis -> nat) :=
  forall i, ((16 * segment_lo (component8 p i) <= v i) *
             (v i <= 16 * segment_hi (component8 p i)))%type.

Definition refined_quaternion_vertex (v : Axis -> nat) : H4 :=
  quat R (refined_center 1024 (v R0)) (refined_center 1024 (v R1))
         (refined_center 1024 (v R2)) (refined_center 1024 (v R3)).

Lemma refined_vertex_coordinate v i :
  quaternion_coordinate (refined_quaternion_vertex v) i =
  refined_center 1024 (v (quaternion_grid_axis i)).
Proof. destruct i; reflexivity. Qed.

Lemma refined_scaled_coordinate v i :
  quaternion_coordinate (refine_quaternion16 (fst (vertex_oct v))) i =
  refined_center 1024 (16 * v (quaternion_grid_axis i)).
Proof.
  unfold refine_quaternion16.
  rewrite quaternion_coordinate_scale, quaternion_fst_coordinate, vertex_coord.
  unfold center, refined_center. cbv beta.
  rewrite int_dist_l, int_mul_neg_r, !int_nat_mul.
  reflexivity.
Qed.

Definition sixteenfold_vertex_cube p (inside : mesh_in_range p) v
  (hv : sixteenfold_mesh_vertex p v) : quaternion_cube 1024 (refined_quaternion_vertex v).
Proof.
  intro i. rewrite refined_vertex_coordinate. apply refined_center_bound.
  exact (leq_trans (snd (hv (quaternion_grid_axis i)))
    (nat_mul_l_monotone 16 (inside (quaternion_grid_axis i)))).
Defined.

Lemma scaled_segment_width K (s : Segment) :
  K * segment_hi s <= K * segment_lo s + K.
Proof.
  destruct s as [a []]; cbn [segment_hi segment_lo fst snd].
  - rewrite nat_mul_succ_r. apply leq_refl.
  - apply leq_add_r.
Qed.

Definition sixteenfold_vertex_near p v (hv : sixteenfold_mesh_vertex p v) :
  quaternion_near 16 (refine_quaternion16 (fst (vertex_oct (lower_corner p))))
    (refined_quaternion_vertex v).
Proof.
  intro i. rewrite refined_scaled_coordinate, refined_vertex_coordinate.
  apply refined_center_near.
  - exact (fst (hv (quaternion_grid_axis i))).
  - exact (leq_trans (snd (hv (quaternion_grid_axis i)))
      (scaled_segment_width 16 (component8 p (quaternion_grid_axis i)))).
Defined.

Definition sixteenfold_facet_coordinate p (inside : mesh_in_range p) v
  (hv : sixteenfold_mesh_vertex p v) i b
  (facet : mesh_facet p (quaternion_grid_axis i) b) :
  (has_sign b (quaternion_coordinate (refined_quaternion_vertex v) i) *
   (1024 <= magnitude (quaternion_coordinate (refined_quaternion_vertex v) i)))%type.
Proof.
  rewrite refined_vertex_coordinate. destruct b.
  - assert (at_top : v (quaternion_grid_axis i) = 2048).
    { apply leq_antisym.
      - exact (leq_trans (snd (hv (quaternion_grid_axis i)))
          (nat_mul_l_monotone 16 (inside (quaternion_grid_axis i)))).
      - exact (leq_trans (nat_mul_l_monotone 16 facet) (fst (hv (quaternion_grid_axis i)))). }
    rewrite at_top. split; [exact tt|exact (leq_refl _)].
  - assert (at_bottom : v (quaternion_grid_axis i) = 0).
    { apply leq_antisym; [|exact (leq_zero_l _)].
      exact (leq_trans (snd (hv (quaternion_grid_axis i))) (nat_mul_l_monotone 16 facet)). }
    rewrite at_bottom. split; [exact tt|exact (leq_refl _)].
Defined.

Definition actual_sixteenfold_representative `{Funext}
  (p : grid_cell 16) (q : grid_cell 16)
  (hq : region_member (output_region QuaternionAlgebra p) q)
  v (hv : sixteenfold_mesh_vertex (first_block 8 8 q) v) :
  QuaternionRefinedRepresentative (first_block 8 8 p) (second_block 8 8 p)
    (refined_quaternion_vertex v).
Proof.
  destruct (fst (output_spec QuaternionAlgebra p q) hq) as [box [unit facets]].
  intros i b sign.
  refine (sixteenfold_facet_coordinate (first_block 8 8 q)
    (active_mesh_range 3 _ box) v hv i b _).
  apply (facets (quaternion_grid_axis i)); [destruct i; reflexivity|exact sign].
Defined.

Definition sixteenfold_free_axis i (free : algebra_axis QuaternionAlgebra i = FreeAxis) :
  {j : QuaternionAxis & quaternion_grid_axis j = i}.
Proof.
  destruct i; try discriminate free.
  - exact (Q0;idpath).
  - exact (Q1;idpath).
  - exact (Q2;idpath).
  - exact (Q3;idpath).
Defined.

Definition sixteenfold_vertex_wall p (hp : in_box 8 p quaternion_box)
  (wall : pattern_flank 127 8 (active_input_pattern 3) p)
  v (hv : sixteenfold_mesh_vertex p v) :
  {i : QuaternionAxis & 1024 <= magnitude (quaternion_coordinate (refined_quaternion_vertex v) i)}.
Proof.
  pose (inside := active_mesh_range 3 p hp).
  destruct (active_mesh_wall 3 p inside wall) as [i at_wall].
  assert (axis_is_i : (wall_coordinate p (i;at_wall)).1 = i).
  { destruct at_wall; reflexivity. }
  pose (bound := transport
    (fun j => 64 <= magnitude (coord (vertex_oct (lower_corner p)) j))
    axis_is_i (wall_coordinate p (i;at_wall)).2).
  pose (support := cell_corner_support QuaternionAlgebra p hp).
  assert (free : algebra_axis QuaternionAlgebra i = FreeAxis).
  { destruct i; try reflexivity;
      first [rewrite (support R4 idpath) in bound | rewrite (support R5 idpath) in bound |
             rewrite (support R6 idpath) in bound | rewrite (support R7 idpath) in bound];
      exact (Empty_rec (not_lt_zero_r 63 bound)). }
  destruct (sixteenfold_free_axis i free) as [j e].
  exists j. destruct at_wall as [low|high].
  - refine (snd (sixteenfold_facet_coordinate p inside v hv j false _)).
    unfold mesh_facet. rewrite e, low. exact (leq_refl _).
  - refine (snd (sixteenfold_facet_coordinate p inside v hv j true _)).
    unfold mesh_facet. rewrite e, high. exact (leq_refl _).
Defined.

Print Assumptions sixteenfold_vertex_near.
Print Assumptions actual_sixteenfold_representative.
Print Assumptions sixteenfold_vertex_wall.
