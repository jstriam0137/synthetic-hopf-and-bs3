(** The carrier acting on arbitrary set-valued observations of the
    target sphere in every division-algebra dimension.  In dimension
    zero the identity observation itself is admissible. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Geometry.GridBoxes
  Cochains.SectionRestriction Cochains.RegionCovers Foundations.NormalizedMaps
  Geometry.GridRegions Geometry.ActiveGrid Algebra.FiniteAlgebra Carriers.ArithmeticCarrier
  Carriers.SetCarrier4 Carriers.SetCarrierTower.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.

Section Observation.
  Context `{Funext} (a : HopfAlgebra) (X : Type0) (setX : IsHSet X).
  Local Notation d := (algebra_dimension a).
  Definition finite_set_reader := canonical_set_reader15
    (@proper_face 16) (@face 16) (grid_weaken 16) (cell_dim 16) (face_reflexive 16)
    (@proper_face 16) (@face 16) (grid_weaken 16) (cell_dim 16)
    (output_region a) (fun q p h => output_monotone a q p (fst h)) X setX (output_solid a X)
    (region_member (active_product_region d)) (active_target_region d) (output_image a).
  Definition finite_set_observation (f : Sphere d -> X) : Sphere d * Sphere d -> X :=
    (active_product_chart d (algebra_dimension_bound a) X)^-1
      (finite_set_reader.1 (active_target_chart d (algebra_dimension_bound a) X f)).
End Observation.

Definition finite_real_carrier_product `{Funext} (x y : Sphere 0) : Sphere 0 :=
  finite_set_observation RealAlgebra (Sphere 0) carrier_sphere_zero_hset idmap (x,y).


