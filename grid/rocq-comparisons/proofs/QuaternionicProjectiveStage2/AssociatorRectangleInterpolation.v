(** The interpolation certificate applies to the actual binary output
    rectangles of the checked construction, not to hypothetical refined
    rectangles.  Every vertex of such a rectangle shares a strict
    coordinate sign with every polynomial product in its source cell.

    This proves arithmetic nonvanishing of the intended comparison
    cylinder.  It does not construct the cylinder's coherent section or
    identify its endpoints with composed carrier readers. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts
  Cochains.RegionCovers Geometry.GridBlocks Geometry.GridRegions
  Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.ActiveGrid
  Geometry.ActiveSigns Geometry.ActiveUnitInclusions
  Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors Carriers.ArithmeticCarrier.
Require Import QuaternionicProjectiveStage2.AssociatorInterpolation.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation O8 := (octonion R).
Local Notation op := (oct_product R).
Local Notation left := (first_block 8 8).
Local Notation right := (second_block 8 8).

Definition actual_rectangle_shared_chart `{Funext} (a : HopfAlgebra)
  (p : grid_cell 16)
  (hp : region_member (active_product_region (algebra_dimension a)) p)
  (q : grid_cell 16) (hq : region_member (output_region a p) q) :
  {i : Axis & {b : Bool & forall v w u,
    mesh_vertex (left p) v -> mesh_vertex (right p) w -> mesh_vertex (left q) u ->
    has_sign b (coord (op (vertex_oct v) (vertex_oct w)) i) *
    has_sign b (coord (vertex_oct u) i)}}.
Proof.
  destruct (algebra_signed_cell a p hp) as [i [b [free sign]]].
  destruct (fst (output_spec a p q) hq) as [box [unit facets]].
  exists i, b. intros v w u hv hw hu. split.
  - exact (sign v w hv hw).
  - rewrite vertex_coord.
    exact (facet_coordinate_sign (left q) i b
      (active_mesh_range (algebra_dimension a) (left q) box)
      (facets i free b sign) u hu).
Defined.

Definition actual_rectangle_interpolation_chart `{Funext} (a : HopfAlgebra)
  (p : grid_cell 16)
  (hp : region_member (active_product_region (algebra_dimension a)) p)
  (q : grid_cell 16) (hq : region_member (output_region a p) q) :
  {i : Axis & {b : Bool & forall v w u m n,
    mesh_vertex (left p) v -> mesh_vertex (right p) w -> mesh_vertex (left q) u ->
    0 < m+n ->
    has_sign b (coord (octonion_homogeneous_segment m n
      (op (vertex_oct v) (vertex_oct w)) (vertex_oct u)) i)}}.
Proof.
  destruct (actual_rectangle_shared_chart a p hp q hq) as [i [b good]].
  exists i, b. intros v w u m n hv hw hu positive.
  destruct (good v w u hv hw hu) as [polynomial representative].
  exact (homogeneous_segment_keeps_chart m n positive _ _ i b polynomial representative).
Defined.

(** The two possible outside multiplications remain nonzero throughout
    the whole homogeneous segment, including its two endpoints. *)
Definition actual_rectangle_outer_interpolation `{Funext} (a : HopfAlgebra)
  (p : grid_cell 16)
  (hp : region_member (active_product_region (algebra_dimension a)) p)
  (q : grid_cell 16) (hq : region_member (output_region a p) q)
  v w u (hv : mesh_vertex (left p) v) (hw : mesh_vertex (right p) w)
  (hu : mesh_vertex (left q) u) m n (positive : 0 < m+n)
  (z : O8) (hz : SignedOctonion z) :
  SignedOctonion (op (octonion_homogeneous_segment m n
    (op (vertex_oct v) (vertex_oct w)) (vertex_oct u)) z) *
  SignedOctonion (op z (octonion_homogeneous_segment m n
    (op (vertex_oct v) (vertex_oct w)) (vertex_oct u))).
Proof.
  destruct (actual_rectangle_shared_chart a p hp q hq) as [i [b good]].
  destruct (good v w u hv hw hu) as [polynomial representative].
  exact (outer_homogeneous_segment_nonvanishing m n positive _ _ z
    i b polynomial representative hz).
Defined.

Print Assumptions actual_rectangle_shared_chart.
Print Assumptions actual_rectangle_interpolation_chart.
Print Assumptions actual_rectangle_outer_interpolation.
