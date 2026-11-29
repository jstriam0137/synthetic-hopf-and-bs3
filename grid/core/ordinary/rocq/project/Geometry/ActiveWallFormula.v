(** Expose the shared wall model of the public active product chart,
    keeping the established equivalences on both factors. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridRegions Geometry.WallUnions Geometry.DoubleWallModel
  Cochains.RegionCovers Geometry.PinnedCharts Geometry.PinnedCarrierCharts Geometry.ActiveGrid Geometry.ActiveSouth
  Geometry.SmallWallCharts Geometry.SmallActiveCharts.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Section Model.
  Context `{Funext} (d : nat) (X : Type0).
  Local Notation F := (@face 16).
  Local Notation pr := (@proper_face 16).
  Local Notation weak := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation ident := (face_reflexive 16).
  Local Notation m := (active_input_pattern d).
  Local Notation wl := (pinned_left_facets 8 8 127 m).
  Local Notation wr := (pinned_right_facets 8 8 127 m).
  Local Notation base := (pinned_product_region 8 8 127 m m).
  Definition active_wall_rectangles := small_pinned_product_rectangles 8 8 127 m m (_ : (16 < 17)%nat) X.
  Definition active_wall_inner_clips := iterated_intersections_base F wr base
    (solid_clips pr F weak rk X wl) active_wall_rectangles.
  Definition active_wall_inner := small_first_wall_equiv pr F weak rk ident X wl base active_wall_inner_clips.
  Definition active_wall_outer := small_second_wall_chart pr F weak rk ident X wl base
    active_wall_inner_clips active_wall_inner wr active_wall_rectangles.
  Context (bound : (d <= 7)%nat).
  Local Opaque first_wall_equiv second_wall_chart pinned_product_rectangles
    pinned_product_arrow_chart.
  Definition active_product_wall_formula (g : Sphere d * Sphere d -> X) :
    small_pinned_product_grid_chart 8 8 127 m m (_ : (16 < 17)%nat)
      d d (active_input_dimension d bound) (active_input_dimension d bound) X g =
    active_wall_outer.1 (active_pair_coordinates d bound X g).
  Proof.
    unfold pinned_product_grid_chart, pinned_product_chart, active_pair_coordinates,
      active_wall_outer, active_wall_inner, active_wall_inner_clips, active_wall_rectangles.
    unfold Geometry.PinnedCharts.second, Geometry.PinnedCharts.first, Geometry.PinnedCharts.prepared.
    cbn [equiv_compose equiv_fun].
    reflexivity.
  Defined.
End Model.
