(** Both finite real division laws for the common arithmetic operation. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Carriers.CollageCoordinates Cochains.FiniteChartSection Carriers.CollageRealTable
  Algebra.FiniteAlgebra Cochains.RealChartCoordinates Homotopy.SignTranslations Spheres.SignControl.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Division.
  Context `{Funext}.
  Definition collage_real_product (x y : Sphere@{Set} 0) := finite_collage_value RealAlgebra (x,y).
  Definition collage_corner_product (b c : Bool) :
    collage_real_product (real_chart_pole b) (real_chart_pole c) = real_chart_pole (sign_product b c) :=
    real_table_section (finite_collage_chart_retract RealAlgebra) b c.
  Local Opaque collage_real_product.
  Definition collage_real_left : forall x, IsEquiv (collage_real_product x) :=
    sign_chart_left real_chart_pole_equiv collage_real_product collage_corner_product.
  Definition collage_real_right : forall y, IsEquiv (fun x => collage_real_product x y) :=
    sign_chart_right real_chart_pole_equiv collage_real_product collage_corner_product.
End Division.


