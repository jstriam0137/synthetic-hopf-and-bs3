(** Unit-axis readback on actual active-grid product charts. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridRegions Geometry.GridBlocks Cochains.SectionRestriction
  Cochains.RegionCovers Geometry.WallUnions Geometry.WallComparison Geometry.WallTransfer Geometry.WallModel
  Geometry.DoubleWallModel Cochains.RestrictAlong Geometry.WallPoleRestriction Cochains.UnitPoleEvaluation Geometry.GridRectangles
  Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.PinnedCarrierCharts Geometry.ActiveGrid
  Geometry.ActiveUnitInclusions Geometry.ActiveUnitBoxes Geometry.ActiveSouth Homotopy.RetractNormalization.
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
  Local Notation res := (restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr F weak rk X).
  Local Notation ct b := (@const17 _ pr F weak rk (region_member b) X).
  Local Notation pat := (active_input_pattern d).
  Local Notation wl := (pinned_left_facets@{_ Set Set Set} 8 8 127 pat).
  Local Notation wr := (pinned_right_facets@{_ Set Set Set} 8 8 127 pat).
  Local Notation base := (pinned_product_region@{Set Set Set} 8 8 127 pat pat).
  Local Notation inside := (active_inner_region@{_ Set Set Set} d).
  Local Notation right := (active_target_region@{_ Set Set Set} d).
  Local Notation left := (active_left_unit_region@{_ Set Set Set} d).
  Local Notation rb := (active_right_unit_box@{Set Set Set} d).
  Local Notation lb := (active_left_unit_box@{Set Set Set} d).
  Local Notation rect := (pinned_product_rectangles@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} 8 8 127 pat pat (_ : 16 < 17) X).
  Local Notation prep := (iterated_intersections_base@{_ Set} F wr base
    (solid_clips@{_ _ _ _ _ _ _ _ _ _ _ Set Set Set _ _ Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set _} pr F weak rk X wl) rect).
  Local Notation first := (first_wall_equiv@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr F weak rk ident X wl base prep).
  Local Notation both := (second_wall_chart@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr F weak rk ident X wl base prep first wr rect).
  Local Notation chart := (pinned_product_grid_chart@{Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set} 8 8 127 pat pat (_ : 16 < 17) d d
    (active_input_dimension d bound) (active_input_dimension d bound) X).
  Local Notation inner_res := (res (active_target_into_inner@{_ Set Set Set} d)).

  Definition active_right_inner_equiv : IsEquiv inner_res.
  Proof.
    pose (u := intersect_region_inclusion F (active_right_box_inside@{Set Set Set} d) (wall_support@{_} F wl)).
    pose (v := right_unit_into_block_walls d).
    pose (e := first_wall_restrict@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _} pr F weak rk ident X wl base prep rb
      (active_right_box_inside@{Set Set Set} d) (active_right_box_rectangles@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} d X)).
    pose (j := same_room_restriction@{Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set} pr F weak rk ident X v (right_unit_from_block_walls d)).
    exact (@isequiv_homotopic _ _ (res v o res u) inner_res
      (@isequiv_compose _ _ _ (res u) e (res v) j)
      (restrict_along@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr F weak rk X v u (active_target_into_inner@{_ Set Set Set} d))).
  Defined.
  Definition active_right_slice_chart (g : Sph -> X) :=
    inner_res (first (fun x => g (active_left_coordinate@{_ Set Set Set} d bound x))).

  Local Opaque res17 cochain17 restrict_region_sections17 first_wall_equiv
    wall_model pinned_product_rectangles.
  Definition active_right_chart_readback (g : Sph * Sph -> X) :
    res (active_right_into_product@{_ Set Set Set} d) (chart g) = active_right_slice_chart (fun x => g (x,South)).
  Proof.
    refine (product_south_slice@{_ _ _} pr F weak rk ident X wl base prep first _ _ rect right
      (fun p h => (active_target_into_inner@{_ Set Set Set} d p h,active_right_box_high@{_ Set Set Set} d p h))
      (active_right_into_product@{_ Set Set Set} d) (active_target_into_inner@{_ Set Set Set} d) (active_pair_coordinates@{Set Set Set _ Set Set Set _ Set} d bound X g) @ _).
    exact (ap (inner_res o first) (active_right_pole_coordinates@{Set Set Set _ Set Set Set} d bound X g)).
  Defined.

  Definition active_left_inner_south (g : wall_sphere@{_} wl -> X) :
    res (active_left_box_into_inner@{_ Set Set Set} d) (first g) = ct lb (g South).
  Proof.
    refine (wall_south_pull@{_ _} pr F weak rk ident X base X (ct base) _ _ base
      (fun _ => idmap) (Geometry.DoubleWallModel.first_ready@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _} pr F weak rk X wl base prep)
      lb (fun p h => (active_left_box_inside@{Set Set Set} d p h,active_left_box_high@{Set Set Set} d p h))
      (active_left_box_into_inner@{_ Set Set Set} d) (active_left_box_inside@{Set Set Set} d) g @ _).
    exact (restriction_constant17 pr F weak rk (active_left_box_inside@{Set Set Set} d) (g South)).
  Defined.
  Local Notation outside := (wall_region@{_} F wr lb).
  Local Notation cross := (intersect_region_inclusion F (active_left_box_into_inner@{_ Set Set Set} d)
    (wall_support@{_} F wr)).
  Local Notation unit := (left_unit_into_block_walls d).
  Local Notation left_inner := (first_wall_equiv@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr F weak rk ident X
    wr lb (active_left_box_rectangles@{Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} d X)).
  Definition active_left_slice_chart (g : Sph -> X) :=
    res unit (left_inner (fun y => g (active_right_coordinate@{_ Set Set Set} d bound y))).
End Readback.


