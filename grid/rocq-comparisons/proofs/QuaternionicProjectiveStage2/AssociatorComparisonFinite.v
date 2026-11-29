(** Nested occurrences of the actual finite-carrier multiplication,
    expressed through the original full carrier reader.

    The reader below is exactly the existing target chart, fifteen-layer
    collage reader, and inverse source chart.  No vertex-only replacement
    or new multiplication is introduced. *)

From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Algebra.FiniteAlgebra
  Carriers.CollageCoordinates Carriers.CollageValue15 Geometry.ActiveGrid
  Geometry.SmallActiveCharts Cochains.PositiveCoordinates Spheres.Hopf.
Require Import QuaternionicProjectiveStage2.AssociatorComparisonNaturality.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Local Open Scope path_scope.
Local Notation comparison_target_chart := (active_target_chart@{Set Set Set Set Set Set Set Set Set Set unit_chart_facets Set Set Set Set unit_chart_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).

Section ActualFiniteReader.
  Context `{Univalence} (a : HopfAlgebra).
  Local Notation d := (algebra_dimension a).
  Local Notation Sph := (Sphere@{Set} d).
  Local Opaque active_target_chart active_product_chart arithmetic_collage_forward.

  Definition finite_map_reader (X : Type0) (f : Sph -> X)
    : Sph * Sph -> X
    := (product_coordinate a X)^-1
      (finite_collage_forward a X
        (comparison_target_chart d (algebra_dimension_bound a) X f)).

  Definition finite_map_reader_identity (x y : Sph)
    : finite_map_reader Sph idmap (x, y) = finite_multiplication a x y.
  Proof.
    unfold finite_map_reader, finite_multiplication, arithmetic_collage_value, product_coordinate.
    reflexivity.
  Defined.

  Local Opaque finite_map_reader finite_multiplication.

  Definition finite_reader_right_nested (x y z : Sph)
    : finite_map_reader Sph (fun u => finite_multiplication a u z) (x, y)
      = finite_multiplication a (finite_multiplication a x y) z.
  Proof.
    refine (ap10 (reader_equiv_at_identity finite_map_reader
      (Build_Equiv _ _ (fun u => finite_multiplication a u z)
        (isequiv_finite_right_translation a z))) (x, y) @ _).
    exact (ap (fun u => finite_multiplication a u z)
      (finite_map_reader_identity x y)).
  Defined.

  Definition finite_reader_left_nested (x y z : Sph)
    : finite_map_reader Sph (finite_multiplication a x) (y, z)
      = finite_multiplication a x (finite_multiplication a y z).
  Proof.
    refine (ap10 (reader_equiv_at_identity finite_map_reader
      (Build_Equiv _ _ (finite_multiplication a x)
        (isequiv_finite_left_translation a x))) (y, z) @ _).
    exact (ap (finite_multiplication a x) (finite_map_reader_identity y z)).
  Defined.
End ActualFiniteReader.

Print Assumptions finite_reader_right_nested.
Print Assumptions finite_reader_left_nested.
