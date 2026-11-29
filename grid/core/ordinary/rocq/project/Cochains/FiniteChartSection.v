(** Coefficient readback of the actual finite map at its product chart. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Geometry.ActiveGrid Carriers.CollageValue15
  Cochains.PositiveCoordinates Carriers.CollageCoordinates.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Notation finite_product_chart := (active_product_chart@{Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Notation finite_target_chart := (active_target_chart@{Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
Section Retract.
  Context `{Funext} (a : HopfAlgebra).
  Local Notation d := (algebra_dimension a).
  Local Notation b := (algebra_dimension_bound a).
  Local Notation Sph := (Sphere@{Set} d).
  Local Notation chart := (finite_product_chart d b Sph).
  Local Notation s := (finite_collage_forward a Sph (finite_target_chart d b Sph idmap)).
  Local Opaque active_target_chart active_product_chart arithmetic_collage_forward arithmetic_collage_value.
  Definition finite_collage_chart_retract :
    @paths@{Set} (product_coefficient a Sph) (chart (finite_collage_value a)) s.
  Proof.
    Local Transparent arithmetic_collage_value.
    exact (@eisretr (Sph * Sph -> Sph) (product_coefficient a Sph) chart (equiv_isequiv chart) s).
  Defined.
End Retract.
