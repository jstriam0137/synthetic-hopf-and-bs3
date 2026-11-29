(** Positive rows divide the very same finite product as the real row. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Algebra.FiniteAlgebra Carriers.CollageValue15 Carriers.CollageCoordinates
  Carriers.CollageAxisEvaluation Homotopy.PositiveSectionHopf Homotopy.PositiveTranslations.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Agreement.
  Context `{Univalence} (a : HopfAlgebra).
  Local Notation Sph := (Sphere@{Set} (algebra_dimension a)).
  Definition collage_product_raw_agrees (xy : Sph * Sph) :
    finite_collage_value a xy = positive_section_product a (collage_product_section a) xy :=
    finite_collage_coordinate a xy.
  Context (k : nat) (dim : algebra_dimension a = S k).
  Definition collage_positive_left (x : Sph) : IsEquiv (fun y => finite_collage_value a (x,y)) :=
    positive_division_left a (collage_product_section a) (collage_product_readback a) k dim
      (finite_collage_value a) collage_product_raw_agrees x.
  Definition collage_positive_right (y : Sph) : IsEquiv (fun x => finite_collage_value a (x,y)) :=
    positive_division_right a (collage_product_section a) (collage_product_readback a) k dim
      (finite_collage_value a) collage_product_raw_agrees y.
End Agreement.
