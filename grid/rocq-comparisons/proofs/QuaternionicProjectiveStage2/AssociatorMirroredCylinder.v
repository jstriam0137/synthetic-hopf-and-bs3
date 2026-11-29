(** The right-nested comparison cylinder: x * ((1024-t) * (y * z) + t * 1024 * u).
    The estimates and full parameter-cell chart mirror the left-nested
    cylinder, retaining the same mesh and the same 76 * N^3 error bound. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core Spaces.Nat.Arithmetic.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.GridBlocks Geometry.BlockExchange
  Geometry.PinnedRectangles Geometry.ActiveGrid Geometry.ActiveSigns
  Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors
  Cochains.RegionCovers Carriers.ArithmeticCarrier.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Require Import QuaternionicProjectiveStage2.AssociatorRefinedBinary.
Require Import QuaternionicProjectiveStage2.AssociatorTernaryGrid.
Require Import QuaternionicProjectiveStage2.AssociatorCylinderBounds.
Require Import QuaternionicProjectiveStage2.AssociatorCylinderMargin.
Require Import QuaternionicProjectiveStage2.AssociatorScaledCoordinates.
Require Import QuaternionicProjectiveStage2.AssociatorCylinderCells.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Local Lemma mirrored_cylinder_error N :
  4 * (1 * (5 * quaternion_cube_power N) + N * (14 * (N * N))) = 76 * quaternion_cube_power N.
Proof.
  rewrite nat_mul_one_l, (nat_mul_assoc N 14 (N * N)), (nat_mul_comm N 14),
    <- (nat_mul_assoc 14 N (N * N)).
  unfold quaternion_cube_power. cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

Theorem quaternion_mirrored_cylinder_variation N a a' b b' (x x' y y' u u' z z' : H4)
  (ha : a <= N) (hb : b <= N) (ha' : a' <= N) (hb' : b' <= N)
  (hx : quaternion_cube N x) (hx' : quaternion_cube N x')
  (hy : quaternion_cube N y) (hu : quaternion_cube N u) (hz' : quaternion_cube N z')
  (da : delta (int_of_nat a) (int_of_nat a') <= 1)
  (db : delta (int_of_nat b) (int_of_nat b') <= 1)
  (dx : quaternion_near 1 x x') (dy : quaternion_near 1 y y')
  (du : quaternion_near 1 u u') (dz : quaternion_near 1 z z') :
  quaternion_near (76 * quaternion_cube_power N)
    (qm z (quaternion_cylinder_inner N a b x y u))
    (qm z' (quaternion_cylinder_inner N a' b' x' y' u')).
Proof.
  refine (transport (fun d => quaternion_near d _ _) (mirrored_cylinder_error N) _).
  refine (quaternion_product_lipschitz N (5 * quaternion_cube_power N) 1 (14 * (N * N))
    z z' _ _ hz' (quaternion_cylinder_inner_cube N a b x y u ha hb hx hy hu) dz _).
  exact (quaternion_cylinder_inner_variation N a a' b b' x x' y y' u u'
    ha' hb' hx hx' hy hu da db dx dy du).
Qed.

Definition quaternion_mirrored_cylinder_signed_chart N (positive : 0 < N) a b
  (ha : a <= N) (hb : b <= N) (x y u z : H4) ix iz
  (hx : quaternion_cube N x) (hy : quaternion_cube N y) (hu : quaternion_cube N u)
  (inner_margin : 256 * sq N <= magnitude
    (quaternion_coordinate (quaternion_cylinder_inner N a b x y u) ix))
  (outer_margin : N <= magnitude (quaternion_coordinate z iz)) :
  {i : QuaternionAxis & {sign : Bool & forall a' b' x' y' u' z',
    a' <= N -> b' <= N -> quaternion_cube N x' -> quaternion_cube N z' ->
    delta (int_of_nat a) (int_of_nat a') <= 1 ->
    delta (int_of_nat b) (int_of_nat b') <= 1 ->
    quaternion_near 1 x x' -> quaternion_near 1 y y' ->
    quaternion_near 1 u u' -> quaternion_near 1 z z' ->
    has_sign sign (quaternion_coordinate
      (qm z' (quaternion_cylinder_inner N a' b' x' y' u')) i)}}.
Proof.
  pose (gap := transport (fun k => 4 * sq (76 * quaternion_cube_power N) < k)
    (nat_mul_comm (sq (256 * sq N)) (sq N)) (quaternion_cylinder_margin_gap N positive)).
  destruct (quaternion_product_rectangular_margin N (256 * sq N)
    (76 * quaternion_cube_power N) z (quaternion_cylinder_inner N a b x y u) iz ix
    outer_margin inner_margin gap) as [i big].
  exists i, (positive_sign (quaternion_coordinate (qm z (quaternion_cylinder_inner N a b x y u)) i)).
  intros a' b' x' y' u' z' ha' hb' hx' hz' da db dx dy du dz.
  exact (margin_keeps_sign _ _ _ big
    (quaternion_mirrored_cylinder_variation N a a' b b' x x' y y' u u' z z'
      ha hb ha' hb' hx hx' hy hu hz' da db dx dy du dz i)).
Defined.

Local Opaque quaternion_mirrored_cylinder_signed_chart quaternion_cylinder_inner
  quaternion_cube_power quaternion_product_rectangular_margin nat_mul sq.

Definition quaternion_original_rectangle_mirrored_chart (p q : grid_cell 8)
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q)
  a b (balance : a + b = 1024) (x y u z : H4)
  (hx : quaternion_cube 1024 x) (hy : quaternion_cube 1024 y)
  (hu : quaternion_cube 1024 u)
  (near_x : quaternion_near 16 (refine_quaternion16 (fst (vertex_oct (lower_corner p)))) x)
  (near_y : quaternion_near 16 (refine_quaternion16 (fst (vertex_oct (lower_corner q)))) y)
  (representative : QuaternionRefinedRepresentative p q u)
  iz (outer_margin : 1024 <= magnitude (quaternion_coordinate z iz)) :
  {i : QuaternionAxis & {sign : Bool & forall a' b' x' y' u' z',
    a' <= 1024 -> b' <= 1024 -> quaternion_cube 1024 x' -> quaternion_cube 1024 z' ->
    delta (int_of_nat a) (int_of_nat a') <= 1 ->
    delta (int_of_nat b) (int_of_nat b') <= 1 ->
    quaternion_near 1 x x' -> quaternion_near 1 y y' ->
    quaternion_near 1 u u' -> quaternion_near 1 z z' ->
    has_sign sign (quaternion_coordinate
      (qm z' (quaternion_cylinder_inner 1024 a' b' x' y' u')) i)}}.
Proof.
  destruct (quaternion_refined_binary_grid_chart p q hp hq wp wq) as [i [sign [old_sign good]]].
  destruct (good x y hx near_x near_y) as [polynomial_sign polynomial_lower].
  destruct (representative i sign old_sign) as [representative_sign representative_lower].
  pose (inner_margin := quaternion_cylinder_inner_margin 1024 (leq_add_r 256 768) a b balance x y u i sign
    polynomial_sign representative_sign
    (transport (fun k => k <= magnitude (quaternion_coordinate (qm x y) i))
      (refined_binary_lower_factor 1024) (leq_lt polynomial_lower)) representative_lower).
  exact (quaternion_mirrored_cylinder_signed_chart 1024 (leq_succ (leq_zero_l 1023)) a b
    (transport (fun k => a <= k) balance (leq_add_r a b))
    (transport (fun k => b <= k) balance (leq_add_l b a)) x y u z i iz
    hx hy hu inner_margin outer_margin).
Defined.

Definition quaternion_mirrored_cylinder_vertex t (v w u z : Axis -> nat) :=
  qm (refined_quaternion_vertex v)
    (quaternion_cylinder_inner 1024 (1024-t) t
       (refined_quaternion_vertex w) (refined_quaternion_vertex z) (refined_quaternion_vertex u)).

Local Opaque quaternion_original_rectangle_mirrored_chart.

Definition quaternion_refined_mirrored_parameter_cell_chart `{Funext}
  (p q r : grid_cell 8)
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (hr : in_box 8 r quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q)
  (wr : pattern_flank 127 8 (active_input_pattern 3) r)
  (out : grid_cell 16)
  (output : region_member (output_region QuaternionAlgebra (join_blocks 8 8 q r)) out)
  (fx fy fz fu : grid_cell 8) (ft : Segment)
  (ix : sixteenfold_cell_inclusion p fx) (iy : sixteenfold_cell_inclusion q fy)
  (iz : sixteenfold_cell_inclusion r fz)
  (iu : sixteenfold_cell_inclusion (first_block 8 8 out) fu)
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
  pose (vu0 := sixteenfold_cell_vertex (first_block 8 8 out) fu iu u0 (lower_is_vertex fu)).
  pose (range_p := active_mesh_range 3 p hp).
  pose (range_q := active_mesh_range 3 q hq).
  pose (range_r := active_mesh_range 3 r hr).
  pose (output_box := fst (fst (output_spec QuaternionAlgebra _ out) output)).
  pose (range_u := active_mesh_range 3 (first_block 8 8 out) output_box).
  pose (rep := actual_sixteenfold_representative _ out output u0 vu0).
  rewrite split_join_first, split_join_second in rep.
  destruct (sixteenfold_vertex_wall p hp wp v0 vx0) as [outside outside_margin].
  pose (balance := nat_add_sub_l_cancel (leq_trans (segment_bounds ft) time_bound)).
  destruct (quaternion_original_rectangle_mirrored_chart q r hq hr wq wr
    (1024-segment_lo ft) (segment_lo ft) balance
    (refined_quaternion_vertex w0) (refined_quaternion_vertex z0)
    (refined_quaternion_vertex u0) (refined_quaternion_vertex v0)
    (sixteenfold_vertex_cube q range_q w0 vy0) (sixteenfold_vertex_cube r range_r z0 vz0)
    (sixteenfold_vertex_cube _ range_u u0 vu0)
    (sixteenfold_vertex_near q w0 vy0) (sixteenfold_vertex_near r z0 vz0)
    rep outside outside_margin) as [i [b good]].
  exists i, b. intros vx vy vz vu t hvx hvy hvz hvu ht.
  exact (good (1024-t) t (refined_quaternion_vertex vy) (refined_quaternion_vertex vz)
    (refined_quaternion_vertex vu) (refined_quaternion_vertex vx)
    (@sub_less 1024 t) (leq_trans (snd ht) time_bound)
    (sixteenfold_vertex_cube q range_q vy (sixteenfold_cell_vertex q fy iy vy hvy))
    (sixteenfold_vertex_cube p range_p vx (sixteenfold_cell_vertex p fx ix vx hvx))
    (segment_complement_near 1024 ft t ht) (segment_natural_near ft t ht)
    (refined_cell_near fy vy hvy) (refined_cell_near fz vz hvz)
    (refined_cell_near fu vu hvu) (refined_cell_near fx vx hvx)).
Defined.

Print Assumptions quaternion_mirrored_cylinder_variation.
Print Assumptions quaternion_refined_mirrored_parameter_cell_chart.
