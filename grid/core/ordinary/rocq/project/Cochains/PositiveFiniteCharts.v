(** The concrete grid path and the full target section used by the finite multiplication. *)
From HoTT Require Import Basics Types HFiber Truncations Spaces.Spheres Homotopy.HSpace.Core.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Geometry.ActiveGrid Carriers.UnitWallCarrier Geometry.MarkedGrid
  Geometry.ActiveChartHeight Cochains.PositiveCoordinates Homotopy.PositiveSectionHopf Carriers.CollageAxisGeometry
  Homotopy.SphericalHopfData.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Notation target_chart := (active_target_chart@{Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Section Finite.
  Context `{Univalence} (a : HopfAlgebra).
  Local Notation d := (algebra_dimension a).
  Local Notation b := (algebra_dimension_bound a).
  Local Notation Sph := (Sphere@{Set} d).
  Definition positive_target17 := target_chart d b Sph idmap.
  Definition positive_coefficient_height : unit_target_coefficient a = positive_target17.1.1.1.1.1.1.1 :=
    active_target_height@{unit_chart_facets} d b Sph idmap.
  Definition positive_grid_path side : positive_axis_mark a UnitsOnRight = positive_axis_mark a side :=
    finite_axis_mark_path@{unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set} d side.
  Context (s : product_coefficient a Sph).
  Definition positive_grid_input side := positive_section_readback a s side (positive_grid_path side).
  Context (read : forall side, positive_grid_input side) (k : nat) (dim : d = S k).
  Definition positive_finite_connected : IsConnected 0 Sph :=
    transport (fun n : nat => IsConnected 0 (Sphere@{Set} n)) dim^ (positive_sphere_connected k).
  Definition positive_finite_hopf : SphericalHopfData d :=
    positive_section_hopf a s positive_grid_path read positive_finite_connected.
  Definition positive_finite_hspace : IsHSpace (psphere d) :=
    positive_section_hspace a s positive_grid_path read positive_finite_connected.
  Definition positive_finite_operation_agrees : spherical_product positive_finite_hopf = positive_finite_hspace := idpath.
End Finite.
