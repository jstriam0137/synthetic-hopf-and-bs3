From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Geometry.SmallCollage Carriers.CollageFiniteAxis Carriers.CollageAxisGeometry Carriers.CollageSourceCut8
  Carriers.JointGridSolid Geometry.ActiveGrid Carriers.UnitWallCarrier Cochains.UnitAxisPrefix
  Carriers.ArithmeticCollage Algebra.FiniteAlgebra Cochains.RegionCovers Carriers.Collage15 Cochains.SourceComparison8
  Geometry.GridRegions Geometry.GridBoxes Carriers.OctonionCarrierCore Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Product.
  Universe axis_facets.
  Local Notation grid_active_target_region := (active_target_region@{axis_facets Set Set Set}) (only parsing).
  Local Notation grid_arithmetic_collage_geometry := (arithmetic_collage_geometry@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_face := (face@{Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_proper_face := (proper_face@{Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_ordinary_grid_weaken := (grid_weaken@{Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_cell_dim := (cell_dim@{Set Set Set}) (only parsing).
  Local Notation grid_unit_axis_into_product := (unit_axis_into_product@{axis_facets Set Set Set}) (only parsing).
  Local Notation grid_active_product_region := (active_product_region@{axis_facets Set Set Set}) (only parsing).
  Local Notation grid_finite_axis_carried8 := (finite_axis_carried8@{axis_facets}) (only parsing).
  Local Notation grid_axis_short := (axis_short@{Set Set Set Set Set Set Set axis_facets Set Set Set}) (only parsing).
  Local Notation grid_finite_axis_action10 := (finite_axis_action10@{axis_facets Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_finite_axis_principal_path := (finite_axis_principal_path@{axis_facets Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_marked_axis_truncation := (marked_axis_truncation@{axis_facets Set Set Set}) (only parsing).
  Local Notation grid_source_cut_link := (source_cut_link@{Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_collage_cut8 := (collage_cut8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_res10 := (res10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_cochain15 := (cochain15@{Set Set Set Set Set}) (only parsing).
  Local Notation grid_res8 := (res8@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Context `{Univalence} (a:HopfAlgebra) (X:Type0).
  Local Notation d := (algebra_dimension a).
  Local Notation G := (grid_arithmetic_collage_geometry a).
  Local Notation U := (region_member (grid_active_product_region d)).
  Local Notation V := (grid_active_target_region d).
  Local Notation P := (@grid_proper_face 16).
  Local Notation F := (@grid_face 16).
  Local Notation w := (grid_ordinary_grid_weaken 16).
  Local Notation rk := (grid_cell_dim 16).
  Context (s:tiny_collage0 G X U V) (v:grid_cochain15 P F w rk U X) (e:tiny_collage8 G X U V)
    (link:tiny_shadow_lift8 G X U V v.1.1.1.1.1.1.1 = tiny_collage_shadow8 G X U V e)
    (hit:tiny_collage_target8 G X U V e=s).
  Definition finite_carried_product_axis10 (side:AxisSide) :
    grid_res10 P F w rk (grid_unit_axis_into_product a side) v.1.1.1.1.1 =
    grid_finite_axis_action10 d side X s.1.1.1.1.1.1.1.
  Proof.
    pose (j := grid_unit_axis_into_product a side).
    pose (l := grid_source_cut_link G X j V v.1.1.1.1.1.1.1 e link).
    refine (equiv_inj (grid_axis_short d (algebra_dimension_bound a) side X) _).
    exact (grid_finite_axis_carried8 a side X s (grid_res8 P F w rk j v.1.1.1.1.1.1.1)
      (grid_collage_cut8 G X j V e) l hit @
      grid_marked_axis_truncation (grid_finite_axis_principal_path d side) X s.1.1.1.1.1.1.1).
  Qed.
End Product.
