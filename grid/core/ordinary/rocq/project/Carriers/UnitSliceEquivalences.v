(** Both concrete unit slice charts identify the sphere mapping space
    with cochains on the respective unit regions of the active product. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridRegions Geometry.GridBlocks
  Cochains.RegionCovers Geometry.WallModel Geometry.DoubleWallModel Geometry.WallUnions
  Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.PinnedDimension Cochains.SectionHeight
  Geometry.ActiveGrid Geometry.ActiveUnitBoxes Geometry.ActiveSouth Geometry.ActiveUnitEvaluation.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Section Slices.
  Context `{Funext} (d : nat) (bound : d <= 7) (X : Type0).
  Local Notation m := (active_input_pattern d).
  Local Notation wl := (pinned_left_facets 8 8 127 m).
  Local Notation wr := (pinned_right_facets 8 8 127 m).
  Local Notation F := (@face 16).
  Local Notation pr := (@proper_face 16).
  Local Notation weak := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation sec U := (region_sections17 pr F weak rk X U).
  Local Notation res := (restrict_region_sections17 pr F weak rk X).
  Local Notation base := (pinned_product_region 8 8 127 m m).
  Local Notation lb := (active_left_unit_box d).
  Local Notation rect := (pinned_product_rectangles 8 8 127 m m (_ : 16 < 17) X).
  Local Notation prep := (iterated_intersections_base F wr base (solid_clips pr F weak rk X wl) rect).
  Local Notation first := (first_wall_equiv pr F weak rk (face_reflexive 16) X wl base prep).
  Local Notation left := (first_wall_equiv pr F weak rk (face_reflexive 16) X wr lb
    (active_left_box_rectangles d X)).
  Local Definition left_coordinate : wall_sphere wl <~> Sphere d.
  Proof.
    exact (Build_Equiv _ _ (active_left_coordinate d bound) _).
  Defined.
  Local Definition right_coordinate : wall_sphere wr <~> Sphere d.
  Proof.
    exact (Build_Equiv _ _ (active_right_coordinate d bound) _).
  Defined.
  Definition active_right_unit_chart : (Sphere d -> X) <~> sec (active_target_region d) :=
    Build_Equiv _ _ (res (active_target_into_inner d)) (active_right_inner_equiv d X)
    oE first oE equiv_functor_arrow' left_coordinate (equiv_idmap X).
  Definition active_left_unit_chart : (Sphere d -> X) <~> sec (active_left_unit_region d) :=
    Build_Equiv _ _ (res (left_unit_into_block_walls d))
      (same_room_restriction pr F weak rk (face_reflexive 16) X
        (left_unit_into_block_walls d) (left_unit_from_block_walls d))
    oE left oE equiv_functor_arrow' right_coordinate (equiv_idmap X).
  Definition active_right_unit_chart_agrees g :
    active_right_unit_chart g = active_right_slice_chart d bound X g := idpath.
  Definition active_left_unit_chart_agrees g :
    active_left_unit_chart g = active_left_slice_chart d bound X g := idpath.

  Local Definition low (pattern : GridAxisPattern 16) (dimension : pattern_dimension 16 pattern = S d) p
    (h : region_member (pinned_cube_boundary 16 127 pattern) p) : rk p < 10 :=
    lt_leq_lt_trans (pinned_sphere_dimension 16 127 pattern d
      (transport (fun k => k <= S d) dimension^ (leq_refl _)) p h)
      (lt_leq_lt_trans bound (_ : 7 < 10)).
  Definition active_right_unit_carrier_chart :=
    truncate10 pr F weak rk (face_reflexive 16) (region_member (active_target_region d)) X
      (low (active_target_pattern d) (active_target_dimension d bound)) oE active_right_unit_chart.
  Definition active_left_unit_carrier_chart :=
    truncate10 pr F weak rk (face_reflexive 16) (region_member (active_left_unit_region d)) X
      (low (active_left_unit_pattern d) (active_left_unit_dimension d bound)) oE active_left_unit_chart.
End Slices.


