(** Spherical translation and Hopf assembly from the two actual unit-section equations. *)
From HoTT Require Import Basics Types HFiber Truncations Spaces.Spheres Homotopy.Suspension Homotopy.HSpace.Core.
From SyntheticHopf Require Import Cochains.SectionProbeDiagram Cochains.PositiveCoordinates Algebra.FiniteAlgebra Geometry.MarkedGrid
  Carriers.UnitWallCarrier Homotopy.SphereProbes Homotopy.RetractNormalization
  Homotopy.SphericalNormalization Homotopy.SphericalEndpoint Homotopy.SphericalHopfData.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Fixed.
  Context `{Univalence} (a : HopfAlgebra).
  Local Notation Sph := (Sphere@{Set} (algebra_dimension a)).
  Definition positive_axis_mark (side : AxisSide) :=
    unit_axis_mark a side.
  Local Notation cut := (product_axis_cut a).
  Local Notation coord := (product_coordinate a).
  Local Notation moving q X := (marked_action (fun m => marked10@{unit_chart_facets} m X) q).
  Context (s : product_coefficient a Sph).
  Definition positive_section_product : Sph * Sph -> Sph := equiv_inverse (coord Sph) s.
  Local Opaque product_coefficient product_coordinate product_axis_cut marked10 unit_target_coefficient.
  Section Axis.
    Context (side : AxisSide) (q : positive_axis_mark UnitsOnRight = positive_axis_mark side).
    Definition positive_section_readback := @paths@{Set} (marked10@{unit_chart_facets} (positive_axis_mark side) Sph)
      (cut side Sph s) (moving q Sph (unit_target_coefficient a)).
    Context (axis_read : positive_section_readback).
    Definition positive_section_probe (Y L : Type0) (loops : uniform_loops Y L) :
      IsEquiv (fun f : Sph -> Y => f o (positive_section_product o unit_axis_parameter a side)).
    Proof.
      exact (section_probe_equiv (unit_axis_parameter a side) (coord Sph) (coord Y) (axis_coordinate a side Y)
        (moving q Y oE unit_target_apply a Y L loops) (cut side Sph) (cut side Y) s
        (moving q Sph (unit_target_coefficient a)) (@product_apply a Sph Y)
        (fun f => section_mark_post f (positive_axis_mark side))
        (product_coordinate_post a Y L loops) (product_axis_post a side Y)
        (product_axis_chart a side Y L loops) (unit_target_post a side q Y L loops) axis_read).
    Defined.
    Definition positive_section_axis_equiv : IsEquiv (positive_section_product o unit_axis_parameter a side).
    Proof.
      pose (p := sphere_probe (algebra_dimension a)).
      exact (probe_detects _ p _ (positive_section_probe (probe_space _ p) (probe_loop_space _ p)
        (probe_uniform_loops _ p))).
    Defined.
  End Axis.
  Context (q : forall side, positive_axis_mark UnitsOnRight = positive_axis_mark side)
    (readback : forall side, positive_section_readback side (q side)).
  Definition positive_at_units side := positive_section_axis_equiv side (q side) (readback side).
  Context (connected : IsConnected 0 Sph).
  Local Definition extend_translation (m : Sph -> Sph -> Sph) (unit : IsEquiv (m South)) (x : Sph) : IsEquiv (m x) :=
    Trunc_rec (fun p : South = x => transport (fun t => IsEquiv (m t)) p unit)
      (@center _ (@isconnected_paths _ (-1) Sph connected South x)).
  Definition positive_mult (x y : Sph) := positive_section_product (x,y).
  Definition positive_left := extend_translation positive_mult (positive_at_units UnitsOnLeft).
  Definition positive_right := extend_translation (fun y x => positive_mult x y) (positive_at_units UnitsOnRight).
  Definition positive_section_hspace : IsHSpace (psphere (algebra_dimension a)) :=
    spherical_normalized_hspace _ positive_mult positive_left positive_right.
  Definition positive_section_hopf : SphericalHopfData (algebra_dimension a) :=
    spherical_hopf_from_raw_translations _ positive_mult positive_left positive_right.
  Definition positive_section_product_agrees : spherical_product positive_section_hopf = positive_section_hspace := idpath.
End Fixed.
