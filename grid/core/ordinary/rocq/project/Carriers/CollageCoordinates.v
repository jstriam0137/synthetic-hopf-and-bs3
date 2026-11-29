(** The common finite lattice operation in the coordinates used for positive probes. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Geometry.ActiveGrid Algebra.FiniteAlgebra Cochains.PositiveCoordinates
  Homotopy.PositiveSectionHopf Cochains.PositiveFiniteCharts Carriers.CollageValue15.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Notation finite_collage_forward := (arithmetic_collage_forward@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation finite_collage_value := (arithmetic_collage_value@{unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Section Product.
  Context `{Univalence} (a : HopfAlgebra).
  Local Notation Sph := (Sphere@{Set} (algebra_dimension a)).
  Definition finite_collage_section : product_coefficient a Sph :=
    finite_collage_forward a Sph (positive_target17 a).
  Local Opaque active_target_chart active_product_chart arithmetic_collage_forward.
  Definition finite_collage_coordinate (xy : Sph * Sph) :
     finite_collage_value a xy = positive_section_product a finite_collage_section xy := idpath.
End Product.
