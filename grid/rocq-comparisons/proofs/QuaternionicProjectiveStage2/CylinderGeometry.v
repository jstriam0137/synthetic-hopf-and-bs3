(** The left interpolation polynomial on the actual seventeen-coordinate
    grid.  The checked rectangle estimate is connected here to the
    decidable signed region used by the full section reader. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.GridBlocks
  Geometry.PinnedRectangles Geometry.ActiveGrid Geometry.ActiveUnitInclusions Geometry.ActiveSigns
  Geometry.GridSphereCharts Geometry.WallUnions
  Algebra.FiniteAlgebra Cochains.Incidence Cochains.RegionCovers Carriers.ArithmeticCarrier.
Require Import QuaternionicAssociativity.FiniteQuaternionCoordinates.
From QuaternionicProjectiveStage2 Require Import GridVertices PolynomialCarrier
  CylinderRegion CylinderRectangleCells AssociatorDirectionalBounds
  AssociatorTernaryGrid AssociatorCylinderCells AssociatorScaledCoordinates
  AssociatorRefinedBinary ScaledBoundary.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.
Local Notation R := integer_ring.
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Definition grid_first_vertex n m (p : grid_cell (n+m)) v
  (h : grid_vertex (n+m) p v)
  : grid_vertex n (first_block n m p) (first_block n m v).
Proof.
  revert p v h; induction n as [|n IH]; intros p v h.
  - exact tt.
  - exact (fst h,IH (snd p) (snd v) (snd h)).
Defined.

Definition grid_second_vertex n m (p : grid_cell (n+m)) v
  (h : grid_vertex (n+m) p v)
  : grid_vertex m (second_block n m p) (second_block n m v).
Proof.
  revert p v h; induction n as [|n IH]; intros p v h.
  - exact h.
  - exact (IH (snd p) (snd v) (snd h)).
Defined.

Definition refined_quaternion_pad (p : grid_cell 4) : grid_cell 8 :=
  join_blocks 4 4 p ((1024,false),((1024,false),((1024,false),((1024,false),tt)))).

Definition refined_quaternion_point (p : grid_vector nat 4) (i : Axis) : nat :=
  let '(a,(b,(c,(d,_)))) := p in
  match i with R0 => a | R1 => b | R2 => c | R3 => d | _ => 1024 end.

Definition refined_padded_vertex p v (h : grid_vertex 4 p v)
  : mesh_vertex (refined_quaternion_pad p) (refined_quaternion_point v).
Proof.
  destruct p as [p0 [p1 [p2 [p3 []]]]], v as [v0 [v1 [v2 [v3 []]]]],
    h as [h0 [h1 [h2 [h3 []]]]].
  intros []; exact h0 || exact h1 || exact h2 || exact h3 ||
    exact (leq_refl 1024,leq_refl 1024).
Defined.

Definition left_cylinder_polynomial (v : grid_vector nat 17) :=
  quaternion_cylinder_vertex (fst (cylinder_t v))
    (refined_quaternion_point (cylinder_x v))
    (refined_quaternion_point (cylinder_y v))
    (refined_quaternion_point (cylinder_u v))
    (refined_quaternion_point (cylinder_z v)).

Definition embedded_quaternion_coordinate (x : quaternion R) i
  : coord (quaternion_embedding x) (quaternion_grid_axis i) = quaternion_coordinate x i.
Proof. destruct i; reflexivity. Defined.

Definition refined_output_boundary `{Funext} p q
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q)
  (u : grid_cell 4)
  (inside : refined_output_rectangle (join_blocks 8 8 p q) (refined_quaternion_pad u))
  : region_member (cube_boundary 4 2047) u.
Proof.
  assert (bound : forall i, segment_hi (component8 (refined_quaternion_pad u)
    (quaternion_grid_axis i)) <= 2048).
  { intro i. exact (leq_trans (snd (inside (quaternion_grid_axis i)))
      (nat_mul_l_monotone 16
        (arithmetic_quaternion_bound (join_blocks 8 8 p q) (quaternion_grid_axis i)))). }
  split.
  - exact ((leq_zero_l _,bound Q0),((leq_zero_l _,bound Q1),
      ((leq_zero_l _,bound Q2),((leq_zero_l _,bound Q3),tt)))).
  - apply (snd (pattern_wall_membership (@face 4) 2047 4 (all_free_pattern 4)
      idmap (fun _ _ h => h) u)).
    destruct (quaternion_refined_binary_grid_chart p q hp hq wp wq)
      as [i [b [sign good]]].
    assert (sign' : cell_sign (first_block 8 8 (join_blocks 8 8 p q))
      (second_block 8 8 (join_blocks 8 8 p q)) (quaternion_grid_axis i) b).
    { rewrite AssociatorCylinderCells.cylinder_first_join,
        AssociatorCylinderCells.cylinder_second_join. exact sign. }
    assert (free : algebra_axis QuaternionAlgebra (quaternion_grid_axis i) = FreeAxis)
      by (destruct i; reflexivity).
    pose (bounds := inside (quaternion_grid_axis i)).
    rewrite (arithmetic_quaternion_selected (join_blocks 8 8 p q)
      (quaternion_grid_axis i) b free sign') in bounds.
    assert (idx : axis_index (quaternion_grid_axis i) < 4) by (destruct i; exact _).
    assert (selected : grid_lookup 4 (FixedAxis 64) (all_free_pattern 4)
      (axis_index (quaternion_grid_axis i)) = FreeAxis) by (destruct i; reflexivity).
    apply (indexed_flank 2047 4 (all_free_pattern 4) u
      (axis_index (quaternion_grid_axis i)) idx selected).
    destruct b.
    + right. destruct i; exact (fst bounds).
    + left. destruct i; exact (snd bounds).
Defined.

Definition left_cylinder_parameter_safe `{Funext}
  (p q r : grid_cell 8)
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (hr : in_box 8 r quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q)
  (wr : pattern_flank 127 8 (active_input_pattern 3) r)
  (s : grid_cell 17)
  (ix : sixteenfold_cell_inclusion p (refined_quaternion_pad (cylinder_x s)))
  (iy : sixteenfold_cell_inclusion q (refined_quaternion_pad (cylinder_y s)))
  (iz : sixteenfold_cell_inclusion r (refined_quaternion_pad (cylinder_z s)))
  (iu : refined_output_rectangle (join_blocks 8 8 p q)
    (refined_quaternion_pad (cylinder_u s)))
  (time_bound : segment_hi (fst (cylinder_t s)) <= 1024)
  : region_member (polynomial_safe_region 17 left_cylinder_polynomial) s.
Proof.
  destruct (quaternion_full_rectangle_cell_chart p q r hp hq hr wp wq wr
    (refined_quaternion_pad (cylinder_x s)) (refined_quaternion_pad (cylinder_y s))
    (refined_quaternion_pad (cylinder_z s)) (refined_quaternion_pad (cylinder_u s))
    (fst (cylinder_t s)) ix iy iz iu time_bound) as [i [b good]].
  apply incidence_mark. exists i, b. intros v h.
  rewrite embedded_quaternion_coordinate.
  pose (hx := grid_first_vertex 4 13 s v h).
  pose (rest := grid_second_vertex 4 13 s v h).
  pose (hy := grid_first_vertex 4 9 _ _ rest).
  pose (rest' := grid_second_vertex 4 9 _ _ rest).
  pose (hz := grid_first_vertex 4 5 _ _ rest').
  pose (rest'' := grid_second_vertex 4 5 _ _ rest').
  pose (hu := grid_first_vertex 4 1 _ _ rest'').
  pose (ht := grid_second_vertex 4 1 _ _ rest'').
  exact (good _ _ _ _ _
    (refined_padded_vertex _ _ hx) (refined_padded_vertex _ _ hy)
    (refined_padded_vertex _ _ hz) (refined_padded_vertex _ _ hu) (fst ht)).
Defined.

Definition left_cylinder_parameter_member `{Funext}
  p q r hp hq hr wp wq wr s ix iy iz iu time_bound
  (boundary : region_member (cylinder_boundary_region 2047 1024) s)
  : region_member (cylinder_safe_region left_cylinder_polynomial) s
  := (boundary, left_cylinder_parameter_safe p q r hp hq hr wp wq wr s ix iy iz iu time_bound).

Print Assumptions left_cylinder_parameter_safe.
