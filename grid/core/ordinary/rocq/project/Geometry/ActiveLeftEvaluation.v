(** Unit-axis readback on actual active-grid product charts. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridRegions Geometry.GridBlocks Cochains.SectionRestriction
  Cochains.RegionCovers Geometry.WallUnions Geometry.WallComparison Geometry.WallTransfer Geometry.WallModel
  Geometry.DoubleWallModel Cochains.RestrictAlong Geometry.WallPoleRestriction Cochains.UnitPoleEvaluation Geometry.GridRectangles
  Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.PinnedCarrierCharts Geometry.ActiveGrid
  Geometry.ActiveUnitInclusions Geometry.ActiveUnitBoxes Geometry.ActiveSouth Geometry.ActiveUnitEvaluation
  Geometry.SmallWallCharts Geometry.SmallUnitCharts Geometry.SmallActiveCharts Geometry.ActiveWallFormula
  Cochains.OuterTransfer Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.
Local Notation F := (@face 16).
Local Notation pr := (@proper_face 16).
Local Notation weak := (grid_weaken 16).
Local Notation rk := (cell_dim 16).
Local Notation ident := (face_reflexive 16).
Local Notation Reg := (DecidableRegion F).

Section Readback.
  Context `{Funext} (d : nat) (bound : d <= 7) (X : Type0).
  Local Notation Sph := (Sphere d).
  Local Notation res := (restrict_region_sections17 pr F weak rk X).
  Local Notation ct b := (@const17 _ pr F weak rk (region_member b) X).
  Local Notation pat := (active_input_pattern d).
  Local Notation wl := (pinned_left_facets 8 8 127 pat).
  Local Notation wr := (pinned_right_facets 8 8 127 pat).
  Local Notation base := (pinned_product_region 8 8 127 pat pat).
  Local Notation inside := (active_inner_region d).
  Local Notation right := (active_target_region d).
  Local Notation left := (active_left_unit_region d).
  Local Notation rb := (active_right_unit_box d).
  Local Notation lb := (active_left_unit_box d).
  Local Notation rect := (active_wall_rectangles d X).
  Local Notation prep := (active_wall_inner_clips d X).
  Local Notation first := (active_wall_inner d X).
  Local Notation chart := (small_pinned_product_grid_chart 8 8 127 pat pat (_ : 16 < 17) d d
    (active_input_dimension d bound) (active_input_dimension d bound) X).
  Local Notation inner_res := (res (active_target_into_inner d)).

  Local Notation outside := (wall_region F wr lb).
  Local Notation cross := (intersect_region_inclusion F (active_left_box_into_inner d)
    (wall_support F wr)).
  Local Notation unit := (left_unit_into_block_walls d).
  Local Notation left_inner := (small_first_wall_equiv pr F weak rk ident X
    wr lb (small_active_left_box_rectangles d X)).
  Local Opaque res17 cochain17 restrict_region_sections17 first_wall_equiv
    second_wall_chart active_wall_rectangles active_wall_inner_clips
    active_left_box_rectangles pinned_product_grid_chart.
  Definition active_left_chart_readback (L : Type0) (loops : uniform_loops X L)
    (g : Sph * Sph -> X) :
    res (active_left_into_product d) (chart g) =
      small_active_left_slice_chart d bound X (fun y => g (South,y)).
  Proof.
    refine ((restrict_along pr F weak rk X unit cross (active_left_into_product d)
      (chart g))^ @ _).
    unfold active_left_slice_chart. apply (ap (res unit)).
    refine (ap (res cross) (active_product_wall_formula d X bound g) @ _).
    unfold active_wall_outer.
    refine (product_inner_slice pr F weak rk ident X wl wr base prep first rect lb
      (active_left_box_into_inner d) (small_active_left_box_rectangles d X) South
      (small_active_left_inner_south d X) L loops (active_pair_coordinates d bound X g) @ _).
    exact (ap left_inner (active_left_pole_coordinates d bound X g)).
  Defined.
End Readback.

