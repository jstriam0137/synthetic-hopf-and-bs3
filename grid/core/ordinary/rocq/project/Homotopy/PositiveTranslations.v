(** Division for a finite product through its two section equations.
    The pointwise identification is oriented from the advertised raw
    operation to evaluation in the actual product coordinates. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Carriers.UnitWallCarrier Cochains.PositiveCoordinates
  Homotopy.PositiveSectionHopf Cochains.PositiveFiniteCharts.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Section Division.
  Context `{Univalence} (a : HopfAlgebra).
  Local Notation Sph := (Sphere@{Set} (algebra_dimension a)).
  Context (s : product_coefficient a Sph) (read : forall side, positive_grid_input a s side)
    (k : nat) (dim : algebra_dimension a = S k) (raw : Sph * Sph -> Sph)
    (same : forall xy, raw xy = positive_section_product a s xy).
  Definition positive_division_left (x : Sph) : IsEquiv (fun y => raw (x,y)) :=
    @isequiv_homotopic _ _ (positive_mult a s x) _
      (positive_left a s (positive_grid_path a) read (positive_finite_connected a k dim) x)
      (fun y => (same (x,y))^).
  Definition positive_division_right (y : Sph) : IsEquiv (fun x => raw (x,y)) :=
    @isequiv_homotopic _ _ (fun x => positive_mult a s x y) _
      (positive_right a s (positive_grid_path a) read (positive_finite_connected a k dim) y)
      (fun x => (same (x,y))^).
End Division.
