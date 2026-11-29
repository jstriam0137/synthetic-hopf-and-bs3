(** The selected product section restricts along each actual arithmetic
    unit axis to the target identity section with its full boundary. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Carriers.CollageCoordinates Carriers.CollageEvaluationPrefix Carriers.CollageProductAxes
  Carriers.CollageAxisGeometry Carriers.CollageBase Carriers.ArithmeticCollage Carriers.ArithmeticCarrier
  Geometry.ActiveGrid Cochains.RegionCovers Geometry.SmallCollage Carriers.UnitWallCarrier
  Algebra.FiniteAlgebra Cochains.PositiveCoordinates Homotopy.PositiveSectionHopf Cochains.PositiveFiniteCharts.
From Independent Require Import ReaderAgreement.
From SyntheticHopf Require Import Carriers.CollageCoordinates.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Section Readback.
  Local Notation small_solid := (output_solid@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_active_target_region := (active_target_region@{unit_chart_facets Set Set Set}) (only parsing).
  Local Notation grid_arithmetic_collage_geometry := (arithmetic_collage_geometry@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_arithmetic_collage_inside := (arithmetic_collage_inside@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_arithmetic_collage_identity := (arithmetic_collage_identity@{Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_arithmetic_collage_image := (arithmetic_collage_image@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set}) (only parsing).
  Local Notation grid_active_product_region := (active_product_region@{unit_chart_facets Set Set Set}) (only parsing).
  Local Notation grid_finite_axis_action10 := (finite_axis_action10@{unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Context `{Univalence} (a : HopfAlgebra).
  Local Notation d := (algebra_dimension a).
  Local Notation X := (Sphere@{Set} d).
  Local Notation G := (grid_arithmetic_collage_geometry a).
  Local Notation U := (region_member (grid_active_product_region d)).
  Local Notation V := (grid_active_target_region d).
  Local Notation solid := (small_solid a X).
  Local Notation t := (positive_target17 a).
  Definition compact_product_section : product_coefficient a X :=
    compact_value_on_original_carriers G X grid_arithmetic_collage_identity (grid_arithmetic_collage_inside a)
      solid U V (grid_arithmetic_collage_image a) t.
  Definition section_agrees :
    @paths@{Set} (product_coefficient a X) compact_product_section (finite_collage_section a) :=
    ap10 (compact_value_agrees G X grid_arithmetic_collage_identity (grid_arithmetic_collage_inside a)
      solid U V (grid_arithmetic_collage_image a)) t.
  Definition compact_finite_value := positive_section_product a compact_product_section.
  Definition finite_value_agrees (xy : X * X) :
    @paths@{Set} X (compact_finite_value xy) (finite_collage_value a xy) :=
    @ap@{Set Set} (product_coefficient a X) X (fun s => positive_section_product a s xy)
      compact_product_section (finite_collage_section a) section_agrees @ (finite_collage_coordinate a xy)^.
End Readback.
