(** Actual scalar product and target charts evaluated at certified corners.
    Both signs are treated by the pole equations of the selected wall chart. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Geometry.SmallActiveCharts Cochains.SingletonSamples Geometry.SmallWallCharts Cochains.GradedSections Cochains.SectionRestriction Cochains.RegionCovers
  Geometry.WallUnions Geometry.WallComparison Geometry.WallModel Geometry.DoubleWallModel
  Carriers.CarrierVertex Cochains.VertexHeight Geometry.ActiveChartHeight Geometry.ActiveWallFormula Geometry.WallVertex Cochains.RealChartCoordinates
  Geometry.GridBoxes Geometry.GridRegions Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.PinnedCarrierCharts
  Geometry.ActiveGrid Geometry.ActiveSouth Cochains.RealCorners Cochains.RealChartFaces.
From SyntheticHopf Require Export Cochains.RealTargetVertex.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.



Section Real.
  Context `{Funext} (bound : (0 <= 7)%nat) (X : Type0).
  Local Notation F := (@face 16).
  Local Notation pr := (@proper_face 16).
  Local Notation weak := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation ident := (face_reflexive 16).
  Local Notation m := (active_input_pattern 0).
  Local Notation wl := (pinned_left_facets 8 8 127 m).
  Local Notation wr := (pinned_right_facets 8 8 127 m).
  Local Notation base := (pinned_product_region 8 8 127 m m).
  Local Notation rect := (active_wall_rectangles 0 X).
  Local Notation prep := (active_wall_inner_clips 0 X).
  Local Notation src := (region_member (active_product_region 0)).
  Local Notation tgt := (region_member (active_target_region 0)).
  Local Notation target := (active_target_pattern 0).
  Local Notation grid := (small_pinned_product_grid_chart 8 8 127 m m (_ : (16 < 17)%nat)
    0 0 (active_input_dimension 0 bound) (active_input_dimension 0 bound) X).
  Local Opaque wall_model first_wall_equiv second_wall_chart
    cochain17 carrier_vertex15 carrier_vertex17 active_wall_rectangles active_wall_inner_clips pinned_cube_rectangles.

  Definition real_product_chart_vertex (b c : Bool) (e : rk (real_corner b c) = 0%nat)
    (u : certificate F src (real_corner b c)) (g : Sphere 0 * Sphere 0 -> X) :
    carrier_vertex15 pr F weak rk src X (real_corner b c) e u (small_active_product_chart 0 bound X g)
      = g (real_chart_pole b,real_chart_pole c).
  Proof.
    refine (ap (carrier_vertex15 pr F weak rk src X (real_corner b c) e u)
      (active_product_height 0 bound X g) @ _).
    refine (vertex15_from17 pr F weak rk src X (real_corner b c) e u (grid g) @ _).
    refine (ap (carrier_vertex17 pr F weak rk src X (real_corner b c) e u)
      (active_product_wall_formula 0 X bound g) @ _).
    unfold active_wall_outer, active_wall_inner.
    refine (single_product_sample pr F weak rk ident X real_left_facet real_right_facet base prep rect
      (real_corner b c) e u b c (real_left_corner_face b c) (real_right_corner_face b c)
      (active_pair_coordinates 0 bound X g) @ _).
    exact (real_pair_coordinates bound X g b c).
  Defined.

End Real.

