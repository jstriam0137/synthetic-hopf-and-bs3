(** A signed chart on each actual refined parameter cell of the
    interpolation cylinder.  Spatial cells lie in sixteenfold scaled
    old cells and old output rectangles; time has 1024 unit intervals.

    The theorem quantifies over every vertex of the whole parameter
    cell.  It supplies the finite arithmetic input for a coherent
    carrier-cylinder comparison, not that comparison itself. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core Spaces.Nat.Arithmetic.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.GridBlocks
  Geometry.PinnedRectangles Geometry.ActiveGrid Geometry.ActiveSigns
  Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors
  Cochains.RegionCovers Carriers.ArithmeticCarrier.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Require Import QuaternionicProjectiveStage2.AssociatorTernaryGrid.
Require Import QuaternionicProjectiveStage2.AssociatorCylinderBounds.
Require Import QuaternionicProjectiveStage2.AssociatorCylinderMargin.
Require Import QuaternionicProjectiveStage2.AssociatorScaledCoordinates.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation qm := (qproduct R).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Local Lemma cylinder_first_join n m (p : grid_cell n) (q : grid_cell m) :
  first_block n m (join_blocks n m p q) = p.
Proof.
  induction n as [|n IH]; [destruct p; reflexivity|].
  destruct p as [a p]. cbn [first_block join_blocks fst snd].
  exact (ap (fun z => (a,z)) (IH p)).
Qed.

Local Lemma cylinder_second_join n m (p : grid_cell n) (q : grid_cell m) :
  second_block n m (join_blocks n m p q) = q.
Proof.
  induction n as [|n IH]; [reflexivity|].
  exact (IH (snd p)).
Qed.

Definition sixteenfold_cell_inclusion (old fine : grid_cell 8) :=
  forall i, in_bounds (component8 fine i)
    (16 * segment_lo (component8 old i),16 * segment_hi (component8 old i)).

Definition sixteenfold_cell_vertex old fine (inside : sixteenfold_cell_inclusion old fine)
  v (hv : mesh_vertex fine v) : sixteenfold_mesh_vertex old v :=
  fun i => (leq_trans (fst (inside i)) (fst (hv i)),
            leq_trans (snd (hv i)) (snd (inside i))).

Definition refined_cell_near p v (hv : mesh_vertex p v) :
  quaternion_near 1 (refined_quaternion_vertex (lower_corner p)) (refined_quaternion_vertex v).
Proof.
  intro i. rewrite 2 refined_vertex_coordinate. apply refined_center_near.
  - exact (fst (hv (quaternion_grid_axis i))).
  - refine (leq_trans (snd (hv (quaternion_grid_axis i))) _).
    pose (width := scaled_segment_width 1 (component8 p (quaternion_grid_axis i))).
    rewrite !nat_mul_one_l in width. exact width.
Defined.

Definition segment_vertex (s : Segment) v :=
  ((segment_lo s <= v) * (v <= segment_hi s))%type.

Definition lower_segment_vertex s : segment_vertex s (segment_lo s) :=
  (leq_refl _, segment_bounds s).

Lemma natural_delta_step n : delta (int_of_nat n) (int_of_nat (S n)) <= 1.
Proof.
  unfold delta. cbv beta.
  rewrite <- int_nat_succ, int_neg_succ, int_add_pred_r, int_add_neg_r.
  exact (leq_refl 1).
Qed.

Lemma natural_delta_refl n : delta (int_of_nat n) (int_of_nat n) <= 1.
Proof. unfold delta. rewrite int_add_neg_r. exact (leq_zero_l 1). Qed.

Definition segment_natural_near s v (hv : segment_vertex s v) :
  delta (int_of_nat (segment_lo s)) (int_of_nat v) <= 1.
Proof.
  destruct s as [a []], hv as [lo hi]; cbn [segment_lo segment_hi fst snd] in *.
  - destruct (leq_succ_dichotomy hi) as [top|bottom].
    + rewrite top. exact (natural_delta_step a).
    + rewrite (leq_antisym lo bottom). apply natural_delta_refl.
  - rewrite (leq_antisym lo hi). apply natural_delta_refl.
Defined.

Lemma natural_delta_pred n : delta (int_of_nat n) (int_of_nat (nat_pred n)) <= 1.
Proof.
  destruct n as [|n]; [exact (natural_delta_refl 0)|].
  rewrite refined_delta_symmetric. exact (natural_delta_step n).
Qed.

Definition segment_complement_near N s v (hv : segment_vertex s v) :
  delta (int_of_nat (N-segment_lo s)) (int_of_nat (N-v)) <= 1.
Proof.
  destruct s as [a []], hv as [lo hi]; cbn [segment_lo segment_hi fst snd] in *.
  - destruct (leq_succ_dichotomy hi) as [top|bottom].
    + rewrite top, nat_sub_succ_r. exact (natural_delta_pred (N-a)).
    + rewrite (leq_antisym lo bottom). apply natural_delta_refl.
  - rewrite (leq_antisym lo hi). apply natural_delta_refl.
Defined.

Definition quaternion_cylinder_vertex t (v w u z : Axis -> nat) :=
  qm (quaternion_cylinder_inner 1024 (1024-t) t
       (refined_quaternion_vertex v) (refined_quaternion_vertex w) (refined_quaternion_vertex u))
     (refined_quaternion_vertex z).

Local Opaque quaternion_cylinder_inner quaternion_original_rectangle_cylinder_chart
  quaternion_cube_power nat_mul sq.

Definition quaternion_refined_parameter_cell_chart `{Funext}
  (p q r : grid_cell 8)
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (hr : in_box 8 r quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q)
  (wr : pattern_flank 127 8 (active_input_pattern 3) r)
  (out : grid_cell 16)
  (output : region_member (output_region QuaternionAlgebra (join_blocks 8 8 p q)) out)
  (fx fy fz fu : grid_cell 8) (ft : Segment)
  (ix : sixteenfold_cell_inclusion p fx) (iy : sixteenfold_cell_inclusion q fy)
  (iz : sixteenfold_cell_inclusion r fz)
  (iu : sixteenfold_cell_inclusion (first_block 8 8 out) fu)
  (time_bound : segment_hi ft <= 1024) :
  {i : QuaternionAxis & {b : Bool & forall vx vy vz vu t,
    mesh_vertex fx vx -> mesh_vertex fy vy -> mesh_vertex fz vz -> mesh_vertex fu vu ->
    segment_vertex ft t -> has_sign b (quaternion_coordinate (quaternion_cylinder_vertex t vx vy vu vz) i)}}.
Proof.
  pose (v0 := lower_corner fx). pose (w0 := lower_corner fy).
  pose (z0 := lower_corner fz). pose (u0 := lower_corner fu).
  pose (vx0 := sixteenfold_cell_vertex p fx ix v0 (lower_is_vertex fx)).
  pose (vy0 := sixteenfold_cell_vertex q fy iy w0 (lower_is_vertex fy)).
  pose (vz0 := sixteenfold_cell_vertex r fz iz z0 (lower_is_vertex fz)).
  pose (vu0 := sixteenfold_cell_vertex (first_block 8 8 out) fu iu u0 (lower_is_vertex fu)).
  pose (range_p := active_mesh_range 3 p hp).
  pose (range_q := active_mesh_range 3 q hq).
  pose (range_r := active_mesh_range 3 r hr).
  pose (output_box := fst (fst (output_spec QuaternionAlgebra _ out) output)).
  pose (range_u := active_mesh_range 3 (first_block 8 8 out) output_box).
  pose (rep := actual_sixteenfold_representative _ out output u0 vu0).
  rewrite cylinder_first_join, cylinder_second_join in rep.
  destruct (sixteenfold_vertex_wall r hr wr z0 vz0) as [outside outside_margin].
  pose (balance := nat_add_sub_l_cancel (leq_trans (segment_bounds ft) time_bound)).
  destruct (quaternion_original_rectangle_cylinder_chart p q hp hq wp wq
    (1024-segment_lo ft) (segment_lo ft) balance
    (refined_quaternion_vertex v0) (refined_quaternion_vertex w0)
    (refined_quaternion_vertex u0) (refined_quaternion_vertex z0)
    (sixteenfold_vertex_cube p range_p v0 vx0) (sixteenfold_vertex_cube q range_q w0 vy0)
    (sixteenfold_vertex_cube _ range_u u0 vu0) (sixteenfold_vertex_cube r range_r z0 vz0)
    (sixteenfold_vertex_near p v0 vx0) (sixteenfold_vertex_near q w0 vy0)
    rep outside outside_margin) as [i [b good]].
  exists i, b. intros vx vy vz vu t hvx hvy hvz hvu ht.
  exact (good (1024-t) t (refined_quaternion_vertex vx) (refined_quaternion_vertex vy)
    (refined_quaternion_vertex vu) (refined_quaternion_vertex vz)
    (@sub_less 1024 t) (leq_trans (snd ht) time_bound)
    (sixteenfold_vertex_cube p range_p vx (sixteenfold_cell_vertex p fx ix vx hvx))
    (sixteenfold_vertex_cube q range_q vy (sixteenfold_cell_vertex q fy iy vy hvy))
    (sixteenfold_vertex_cube _ range_u vu (sixteenfold_cell_vertex _ fu iu vu hvu))
    (segment_complement_near 1024 ft t ht) (segment_natural_near ft t ht)
    (refined_cell_near fx vx hvx) (refined_cell_near fy vy hvy)
    (refined_cell_near fu vu hvu) (refined_cell_near fz vz hvz)).
Defined.

Print Assumptions quaternion_refined_parameter_cell_chart.
