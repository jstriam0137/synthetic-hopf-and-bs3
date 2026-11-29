(** Refined representatives of the whole original output rectangle.
    There is no assumption that a fine cell lies over one chosen old
    output cell.  This is the input shape needed by parameter boxes. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core Spaces.Nat.Arithmetic.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.GridBlocks
  Geometry.PinnedRectangles Geometry.ActiveGrid Geometry.ActiveSigns
  Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors
  Cochains.RegionCovers Carriers.ArithmeticCarrier.
From QuaternionicProjectiveStage2 Require Import AssociatorDirectionalBounds
  AssociatorTernaryGrid AssociatorCylinderBounds AssociatorCylinderMargin
  AssociatorScaledCoordinates AssociatorCylinderCells AssociatorRefinedBinary.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Local Notation R := integer_ring.
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Section RefinedRectangle.
  Context `{Funext}.

  Definition refined_output_rectangle (p : grid_cell 16) (u : grid_cell 8) :=
    forall i, in_bounds (component8 u i)
      (16 * fst (arithmetic_bounds QuaternionAlgebra p i),
       16 * snd (arithmetic_bounds QuaternionAlgebra p i)).

  Definition arithmetic_quaternion_bound p i :
    snd (arithmetic_bounds QuaternionAlgebra p i) <= 128.
  Proof.
    unfold arithmetic_bounds.
    destruct i; cbn [algebra_axis algebra_dimension active_input_pattern
      initial_free_axes grid_lookup fst snd];
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      exact (leq_refl _) || exact (leq_zero_l _) || exact (leq_add_r 64 64).
  Defined.

  Definition arithmetic_quaternion_selected p i b
    (free : algebra_axis QuaternionAlgebra i = FreeAxis)
    (sign : cell_sign (first_block 8 8 p) (second_block 8 8 p) i b)
    : arithmetic_bounds QuaternionAlgebra p i =
      if b then (128,128) else (0,0).
  Proof.
    unfold arithmetic_bounds. rewrite free.
    destruct b.
    - destruct (decide_cell_sign (first_block 8 8 p) (second_block 8 8 p) i true)
        as [yes|no]; [reflexivity|exact (Empty_rec (no sign))].
    - destruct (decide_cell_sign (first_block 8 8 p) (second_block 8 8 p) i true)
        as [yes|no].
      + exact (Empty_rec (signs_exclusive _ _ i yes sign)).
      + destruct (decide_cell_sign (first_block 8 8 p) (second_block 8 8 p) i false)
          as [yes|no']; [reflexivity|exact (Empty_rec (no' sign))].
  Defined.

  Definition refined_output_rectangle_cube p u (inside : refined_output_rectangle p u)
    v (hv : mesh_vertex u v) : quaternion_cube 1024 (refined_quaternion_vertex v).
  Proof.
    intro i. rewrite refined_vertex_coordinate. apply refined_center_bound.
    exact (leq_trans (snd (hv (quaternion_grid_axis i)))
      (leq_trans (snd (inside (quaternion_grid_axis i)))
        (nat_mul_l_monotone 16 (arithmetic_quaternion_bound p (quaternion_grid_axis i))))).
  Defined.

  Definition refined_output_rectangle_representative p u
    (inside : refined_output_rectangle p u) v (hv : mesh_vertex u v)
    : QuaternionRefinedRepresentative (first_block 8 8 p) (second_block 8 8 p)
        (refined_quaternion_vertex v).
  Proof.
    intros i b sign.
    assert (free : algebra_axis QuaternionAlgebra (quaternion_grid_axis i) = FreeAxis)
      by (destruct i; reflexivity).
    pose (bounds := inside (quaternion_grid_axis i)).
    rewrite (arithmetic_quaternion_selected p (quaternion_grid_axis i) b free sign) in bounds.
    rewrite refined_vertex_coordinate. destruct b.
    - assert (at_top : v (quaternion_grid_axis i) = 2048).
      { apply leq_antisym.
        - exact (leq_trans (snd (hv (quaternion_grid_axis i))) (snd bounds)).
        - exact (leq_trans (fst bounds) (fst (hv (quaternion_grid_axis i)))). }
      rewrite at_top. exact (tt,leq_refl _).
    - assert (at_bottom : v (quaternion_grid_axis i) = 0).
      { apply leq_antisym; [|exact (leq_zero_l _)].
        exact (leq_trans (snd (hv (quaternion_grid_axis i))) (snd bounds)). }
      rewrite at_bottom. exact (tt,leq_refl _).
  Defined.

  Definition quaternion_full_rectangle_cell_chart
    (p q r : grid_cell 8)
    (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
    (hr : in_box 8 r quaternion_box)
    (wp : pattern_flank 127 8 (active_input_pattern 3) p)
    (wq : pattern_flank 127 8 (active_input_pattern 3) q)
    (wr : pattern_flank 127 8 (active_input_pattern 3) r)
    (fx fy fz fu : grid_cell 8) (ft : Segment)
    (ix : sixteenfold_cell_inclusion p fx) (iy : sixteenfold_cell_inclusion q fy)
    (iz : sixteenfold_cell_inclusion r fz)
    (iu : refined_output_rectangle (join_blocks 8 8 p q) fu)
    (time_bound : segment_hi ft <= 1024) :
    {i : QuaternionAxis & {b : Bool & forall vx vy vz vu t,
      mesh_vertex fx vx -> mesh_vertex fy vy -> mesh_vertex fz vz -> mesh_vertex fu vu ->
      segment_vertex ft t -> has_sign b (quaternion_coordinate
        (quaternion_cylinder_vertex t vx vy vu vz) i)}}.
  Proof.
    pose (v0 := lower_corner fx). pose (w0 := lower_corner fy).
    pose (z0 := lower_corner fz). pose (u0 := lower_corner fu).
    pose (vx0 := sixteenfold_cell_vertex p fx ix v0 (lower_is_vertex fx)).
    pose (vy0 := sixteenfold_cell_vertex q fy iy w0 (lower_is_vertex fy)).
    pose (vz0 := sixteenfold_cell_vertex r fz iz z0 (lower_is_vertex fz)).
    pose (range_p := active_mesh_range 3 p hp).
    pose (range_q := active_mesh_range 3 q hq).
    pose (range_r := active_mesh_range 3 r hr).
    pose (rep := refined_output_rectangle_representative _ fu iu u0 (lower_is_vertex fu)).
    rewrite AssociatorCylinderCells.cylinder_first_join,
      AssociatorCylinderCells.cylinder_second_join in rep.
    destruct (sixteenfold_vertex_wall r hr wr z0 vz0) as [outside outside_margin].
    pose (balance := nat_add_sub_l_cancel (leq_trans (segment_bounds ft) time_bound)).
    destruct (quaternion_original_rectangle_cylinder_chart p q hp hq wp wq
      (1024-segment_lo ft) (segment_lo ft) balance
      (refined_quaternion_vertex v0) (refined_quaternion_vertex w0)
      (refined_quaternion_vertex u0) (refined_quaternion_vertex z0)
      (sixteenfold_vertex_cube p range_p v0 vx0) (sixteenfold_vertex_cube q range_q w0 vy0)
      (refined_output_rectangle_cube _ fu iu u0 (lower_is_vertex fu))
      (sixteenfold_vertex_cube r range_r z0 vz0)
      (sixteenfold_vertex_near p v0 vx0) (sixteenfold_vertex_near q w0 vy0)
      rep outside outside_margin) as [i [b good]].
    exists i, b. intros vx vy vz vu t hvx hvy hvz hvu ht.
    exact (good (1024-t) t (refined_quaternion_vertex vx) (refined_quaternion_vertex vy)
      (refined_quaternion_vertex vu) (refined_quaternion_vertex vz)
      (@sub_less 1024 t) (leq_trans (snd ht) time_bound)
      (sixteenfold_vertex_cube p range_p vx (sixteenfold_cell_vertex p fx ix vx hvx))
      (sixteenfold_vertex_cube q range_q vy (sixteenfold_cell_vertex q fy iy vy hvy))
      (refined_output_rectangle_cube _ fu iu vu hvu)
      (segment_complement_near 1024 ft t ht) (segment_natural_near ft t ht)
      (refined_cell_near fx vx hvx) (refined_cell_near fy vy hvy)
      (refined_cell_near fu vu hvu) (refined_cell_near fz vz hvz)).
  Defined.
End RefinedRectangle.

Print Assumptions refined_output_rectangle_representative.
Print Assumptions quaternion_full_rectangle_cell_chart.
