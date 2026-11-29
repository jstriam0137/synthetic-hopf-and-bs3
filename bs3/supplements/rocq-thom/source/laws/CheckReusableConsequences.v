(** A typed external client of the supplement. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres Homotopy.HSpace.Core.
From SupplementReuse Require Import QuaternionicAndOctonionicLaws.

Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Notation m := (@hspace_op _ plane_octonions).
Local Notation e := (point (psphere 7)).

Definition flexible : forall x y, m (m x y) x = m x (m y x) := octonion_flexible.
Definition left_alternative : forall x y, m (m x x) y = m x (m x y) := octonion_alternative_left.
Definition right_alternative : forall x y, m (m y x) x = m y (m x x) := octonion_alternative_right.
Definition left_unit_face : forall y z, m (m e y) (m z e) = m e (m (m y z) e) :=
  octonion_moufang_left_unit.
Definition middle_unit_face : forall x z, m (m x e) (m z x) = m x (m (m e z) x) :=
  octonion_moufang_middle_unit.
Definition right_unit_face : forall x y, m (m x y) (m e x) = m x (m (m y e) x) :=
  octonion_moufang_right_unit.

Check family_readback.
Check loop_product_defect_null.
Check selected_product_defect_null.
Check cayley_line_connected.
Check restrict_to_cayley_line.
Print Assumptions flexible.
Print Assumptions left_alternative.
Print Assumptions right_alternative.
Print Assumptions left_unit_face.
Print Assumptions middle_unit_face.
Print Assumptions right_unit_face.
Print Assumptions family_readback.
Print Assumptions loop_product_defect_null.
Print Assumptions selected_product_defect_null.
Print Assumptions cayley_line_connected.
Print Assumptions restrict_to_cayley_line.
