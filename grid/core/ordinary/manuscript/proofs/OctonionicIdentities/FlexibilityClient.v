(** External client, with the six contracts stated against the accepted operation. *)
From HoTT Require Import Basics Types Spaces.Spheres.
Require Import SyntheticHopf.Algebra.FiniteAlgebra SyntheticHopf.Spheres.Hopf.
Require Import OctonionicIdentities.FlexibleMoufang.
Unset Allow StrictProp.
Section Client.
  Context `{Univalence}.
  Local Notation m := (sphere_multiplication OctonionAlgebra).
  Local Notation e := (sphere_unit OctonionAlgebra).
  Definition alt_left : forall x y : Sphere@{Set} 7, m (m x x) y = m x (m x y)
    := octonionic_left_alternative.
  Definition flexible : forall x y : Sphere@{Set} 7, m (m x y) x = m x (m y x)
    := octonionic_flexibility.
  Definition alt_right : forall x y : Sphere@{Set} 7, m (m y x) x = m y (m x x)
    := octonionic_right_alternative.
  Definition moufang_e_y_z : forall y z : Sphere@{Set} 7, m (m e y) (m z e) = m e (m (m y z) e)
    := octonionic_moufang_first_unit.
  Definition moufang_x_e_z : forall x z : Sphere@{Set} 7, m (m x e) (m z x) = m x (m (m e z) x)
    := octonionic_moufang_middle_unit.
  Definition moufang_x_y_e : forall x y : Sphere@{Set} 7, m (m x y) (m e x) = m x (m (m y e) x)
    := octonionic_moufang_last_unit.
End Client.
Check @alt_left.
Check @flexible.
Check @alt_right.
Check @moufang_e_y_z.
Check @moufang_x_e_z.
Check @moufang_x_y_e.
Print Assumptions alt_left.
Print Assumptions flexible.
Print Assumptions alt_right.
Print Assumptions moufang_e_y_z.
Print Assumptions moufang_x_e_z.
Print Assumptions moufang_x_y_e.
