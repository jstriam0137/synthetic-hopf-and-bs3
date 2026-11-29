(** Fixed-universe product and target observations for the lattice carrier. *)
From HoTT Require Import Basics Types Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Carriers.OctonionCarrierCore Geometry.GridBoxes Cochains.GradedSections Cochains.CochainMatching
  Cochains.SectionProbeDiagram Cochains.SectionRestriction Geometry.GridRegions Geometry.ActiveGrid Cochains.RegionCovers
  Algebra.FiniteAlgebra Carriers.UnitWallCarrier Cochains.UnitAxisPrefix Carriers.UnitSliceEquivalences
  Geometry.MarkedGrid Geometry.SmallActiveCharts
  Cochains.ProductPostHeight Cochains.SectionPost15 Carriers.LeftCarrierSlice Carriers.RightCarrierSlice
  Cochains.TargetPost Cochains.SectionPost10 Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Universe unit_chart_facets.
Definition section_mark_post {X Y : Type0} (f : X -> Y) (m : MarkedGrid@{unit_chart_facets}) : marked10 m X -> marked10 m Y :=
  post10 (marked_proper m) (fst (fst m.2)) (marked_weak m) (snd (fst m.2)) (snd m.2) f.
Local Notation probe_product_chart := (active_product_chart@{Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Local Notation left_axis_chart := (active_left_unit_carrier_chart@{Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Local Notation right_axis_chart := (active_right_unit_carrier_chart@{unit_chart_facets Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Local Notation probe_left_slice := (active_left_carrier_slice@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets}) (only parsing).
Local Notation probe_right_slice := (active_right_carrier_slice@{Set Set Set unit_chart_facets}) (only parsing).
Section Charts.
  Context `{Univalence} (a : HopfAlgebra).
  Local Notation d := (algebra_dimension a).
  Local Notation b := (algebra_dimension_bound a).
  Local Notation Sph := (Sphere@{Set} d).
  Local Notation F := (@face@{Set Set Set Set Set Set Set Set Set Set Set Set} 16).
  Local Notation P := (@proper_face@{Set Set Set Set Set Set Set Set Set Set Set Set Set} 16).
  Local Notation w := (grid_weaken@{Set Set Set Set Set Set Set Set Set Set Set Set} 16).
  Local Notation rk := (cell_dim@{Set Set Set} 16).
  Local Notation U := (region_member (active_product_region@{unit_chart_facets Set Set Set} d)).
  Definition unit_axis_mark (side : AxisSide) := mark_grid@{unit_chart_facets} (grid_cell@{Set Set Set} 16) F rk
    (region_member (unit_axis_regions@{unit_chart_facets Set Set Set} d side)).
  Definition unit_axis_parameter (side : AxisSide) (x : Sph) : Sph * Sph :=
    match side with UnitsOnLeft => (South,x) | UnitsOnRight => (x,South) end.
  Definition product_coefficient (X : Type0) : Type0 := cochain15@{Set Set Set Set Set} P F w rk U X.
  Definition product_axis_cut (side : AxisSide) (X : Type0) (s : product_coefficient X) :
    marked10 (unit_axis_mark side) X :=
    res10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set} P F w rk
      (unit_axis_into_product@{unit_chart_facets Set Set Set} a side) s.1.1.1.1.1.
  Definition product_coordinate (X : Type0) : (Sph * Sph -> X) <~> product_coefficient X :=
    probe_product_chart d b X.
  Definition axis_coordinate (side : AxisSide) (X : Type0) :
    (Sph -> X) <~> marked10 (unit_axis_mark side) X :=
    match side with
    | UnitsOnLeft => left_axis_chart d b X
    | UnitsOnRight => right_axis_chart d b X
    end.
  Definition unit_target_coefficient : marked10 (unit_axis_mark UnitsOnRight) Sph :=
    active_target_section@{unit_chart_facets} d b.
  Definition product_apply {X Y : Type0} (f : X -> Y) : product_coefficient X -> product_coefficient Y :=
    post15 P F w rk U f.
  Local Opaque active_product_chart active_target_chart active_target_carrier_chart.
  Local Opaque product_coefficient cochain15 cochain10 post15 post10 res10.
  Local Opaque product_coordinate product_apply.
  Definition product_coordinate_post (Y L : Type0) (loops : uniform_loops Y L) (f : Sph -> Y) (g : Sph * Sph -> Sph) :
    @paths@{Set} (product_coefficient Y) (@product_apply Sph Y f (product_coordinate Sph g)) (product_coordinate Y (f o g)).
  Proof.
    Local Transparent product_coordinate product_coefficient product_apply.
    unfold product_coordinate, product_apply.
    exact (active_product_carrier_post@{unit_chart_facets} d b Sph Y L loops f g).
  Defined.
  Local Transparent post10 res10.
  Definition product_axis_post (side : AxisSide) (Y : Type0) (f : Sph -> Y) (s : product_coefficient Sph) :
    section_mark_post f (unit_axis_mark side) (product_axis_cut side Sph s) =
    product_axis_cut side Y (@product_apply Sph Y f s).
  Proof.
    Local Transparent product_apply post15.
    exact (post_restrict10 P F w rk (unit_axis_into_product@{unit_chart_facets Set Set Set} a side) f s.1.1.1.1.1).
  Defined.
  Local Opaque axis_coordinate product_coordinate product_coefficient product_axis_cut.
  Definition product_axis_chart (side : AxisSide) (Y L : Type0) (loops : uniform_loops Y L) (g : Sph * Sph -> Y) :
    @paths@{Set} (marked10@{unit_chart_facets} (unit_axis_mark side) Y)
      (product_axis_cut side Y (product_coordinate Y g)) (axis_coordinate side Y (g o unit_axis_parameter side)).
  Proof.
    Local Transparent axis_coordinate product_coordinate product_coefficient product_axis_cut.
    destruct side.
    - exact (probe_left_slice d b Y L loops g).
    - exact (probe_right_slice d b Y g).
  Defined.
  Definition unit_target_apply (Y L : Type0) (loops : uniform_loops Y L) :
    (Sph -> Y) <~> marked10@{unit_chart_facets} (unit_axis_mark UnitsOnRight) Y :=
    Build_Equiv _ _ _ (active_target_post_universal@{unit_chart_facets} d b Y L loops).
  Definition unit_target_post (side : AxisSide) (q : unit_axis_mark UnitsOnRight =
      unit_axis_mark side)
    (Y L : Type0) (loops : uniform_loops Y L) (f : Sph -> Y) :
    section_mark_post f (unit_axis_mark side)
      (marked_action (fun m => marked10@{unit_chart_facets} m Sph) q unit_target_coefficient) =
    marked_action (fun m => marked10@{unit_chart_facets} m Y) q (unit_target_apply Y L loops f) :=
    (marked_natural (fun m => marked10@{unit_chart_facets} m Sph) (fun m => marked10@{unit_chart_facets} m Y)
      (section_mark_post f) q unit_target_coefficient)^.
End Charts.
