(** The mirrored cylinder chart over the full original binary output
    rectangle, without choosing an intermediate coarse output cell. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core Spaces.Nat.Arithmetic.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.GridBlocks Geometry.BlockExchange
  Geometry.PinnedRectangles Geometry.ActiveGrid Geometry.ActiveSigns
  Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra.
From QuaternionicProjectiveStage2 Require Import AssociatorDirectionalBounds
  AssociatorTernaryGrid AssociatorCylinderMargin AssociatorScaledCoordinates
  AssociatorCylinderCells AssociatorMirroredCylinder CylinderRectangleCells.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).
Local Opaque quaternion_original_rectangle_mirrored_chart.

Definition quaternion_full_rectangle_mirrored_cell_chart `{Funext}
  (p q r : grid_cell 8)
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (hr : in_box 8 r quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q)
  (wr : pattern_flank 127 8 (active_input_pattern 3) r)
  (fx fy fz fu : grid_cell 8) (ft : Segment)
  (ix : sixteenfold_cell_inclusion p fx) (iy : sixteenfold_cell_inclusion q fy)
  (iz : sixteenfold_cell_inclusion r fz)
  (iu : refined_output_rectangle (join_blocks 8 8 q r) fu)
  (time_bound : segment_hi ft <= 1024) :
  {i : QuaternionAxis & {b : Bool & forall vx vy vz vu t,
    mesh_vertex fx vx -> mesh_vertex fy vy -> mesh_vertex fz vz -> mesh_vertex fu vu ->
    segment_vertex ft t -> has_sign b
      (quaternion_coordinate (quaternion_mirrored_cylinder_vertex t vx vy vu vz) i)}}.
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
  rewrite split_join_first, split_join_second in rep.
  destruct (sixteenfold_vertex_wall p hp wp v0 vx0) as [outside outside_margin].
  pose (balance := nat_add_sub_l_cancel (leq_trans (segment_bounds ft) time_bound)).
  destruct (quaternion_original_rectangle_mirrored_chart q r hq hr wq wr
    (1024-segment_lo ft) (segment_lo ft) balance
    (refined_quaternion_vertex w0) (refined_quaternion_vertex z0)
    (refined_quaternion_vertex u0) (refined_quaternion_vertex v0)
    (sixteenfold_vertex_cube q range_q w0 vy0) (sixteenfold_vertex_cube r range_r z0 vz0)
    (refined_output_rectangle_cube _ fu iu u0 (lower_is_vertex fu))
    (sixteenfold_vertex_near q w0 vy0) (sixteenfold_vertex_near r z0 vz0)
    rep outside outside_margin) as [i [b good]].
  exists i,b. intros vx vy vz vu t hvx hvy hvz hvu ht.
  exact (good (1024-t) t (refined_quaternion_vertex vy) (refined_quaternion_vertex vz)
    (refined_quaternion_vertex vu) (refined_quaternion_vertex vx)
    (@sub_less 1024 t) (leq_trans (snd ht) time_bound)
    (sixteenfold_vertex_cube q range_q vy (sixteenfold_cell_vertex q fy iy vy hvy))
    (sixteenfold_vertex_cube p range_p vx (sixteenfold_cell_vertex p fx ix vx hvx))
    (segment_complement_near 1024 ft t ht) (segment_natural_near ft t ht)
    (refined_cell_near fy vy hvy) (refined_cell_near fz vz hvz)
    (refined_cell_near fu vu hvu) (refined_cell_near fx vx hvx)).
Defined.

Print Assumptions quaternion_full_rectangle_mirrored_cell_chart.
