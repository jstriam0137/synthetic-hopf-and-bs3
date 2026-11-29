(** Actual scalar product and target charts evaluated at certified corners.
    Both signs are treated by the pole equations of the selected wall chart. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Geometry.SmallActiveCharts Geometry.SmallWallCharts Cochains.GradedSections Cochains.SectionRestriction Cochains.RegionCovers
  Geometry.WallUnions Geometry.WallComparison Geometry.WallModel Geometry.DoubleWallModel
  Carriers.CarrierVertex Cochains.VertexHeight Geometry.ActiveChartHeight Cochains.SingletonSamples Geometry.WallVertex Cochains.RealChartCoordinates
  Geometry.GridBoxes Geometry.GridRegions Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.PinnedCarrierCharts
  Geometry.ActiveGrid Geometry.ActiveSouth Cochains.RealCorners Cochains.RealChartFaces.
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
  Local Notation src := (region_member (active_product_region 0)).
  Local Notation tgt := (region_member (active_target_region 0)).
  Local Notation target := (active_target_pattern 0).
  Local Notation grid := (small_pinned_product_grid_chart 8 8 127 m m (_ : (16 < 17)%nat)
    0 0 (active_input_dimension 0 bound) (active_input_dimension 0 bound) X).
  Local Opaque wall_model first_wall_equiv second_wall_chart
    cochain17 carrier_vertex15 carrier_vertex17 pinned_cube_rectangles.

  Local Notation target_basis := (small_first_wall_equiv pr F weak rk ident X
    (pinned_cube_facets 16 127 target) (pinned_cube_region 16 127 target)
    (small_pinned_cube_rectangles 16 127 target (_ : (16 < 17)%nat) X)).
  Local Definition real_target_wall_formula (g : Sphere 0 -> X) :
    small_active_target_chart 0 bound X g = target_basis (real_target_coordinates bound X g).
  Proof.
    unfold active_target_chart, pinned_sphere_grid_chart, pinned_cube_chart, pinned_cube_arrow_chart,
      real_target_coordinates. reflexivity.
  Defined.
  Definition real_target_chart_vertex (b : Bool) (e : rk (real_corner b true) = 0%nat)
    (u : certificate F tgt (real_corner b true)) (g : Sphere 0 -> X) :
    carrier_vertex17 pr F weak rk tgt X (real_corner b true) e u (small_active_target_chart 0 bound X g)
      = g (real_chart_pole b).
  Proof.
    refine (ap (carrier_vertex17 pr F weak rk tgt X (real_corner b true) e u)
      (real_target_wall_formula g) @ _).
    refine (single_first_sample pr F weak rk ident X real_target_facet
      (pinned_cube_region 16 127 target) (small_pinned_cube_rectangles 16 127 target (_ : (16 < 17)%nat) X)
      (real_corner b true) e u b (real_target_corner_face b) (real_target_coordinates bound X g) @ _).
    exact (real_target_pole_coordinates bound X g b).
  Defined.
End Real.


