(** Three repeated-variable associator laws and the three separate unit faces
    of the Moufang identity for the accepted sphere multiplication. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres.
Require Import SyntheticHopf.Algebra.FiniteAlgebra SyntheticHopf.Spheres.Hopf.
Require Import OctonionicIdentities.SuspensionAssociators.
Unset Allow StrictProp.
Local Open Scope path_scope.

Section Octonionic.
  Context `{Univalence}.
  Local Opaque sphere_hspace.
  Local Notation m := (sphere_multiplication OctonionAlgebra).
  Local Notation e := (sphere_unit OctonionAlgebra).
  Local Notation L := (sphere_left_identity OctonionAlgebra).
  Local Notation R := (sphere_right_identity OctonionAlgebra).
  Local Definition accepted_unit_seam : L e = R e := sphere_unit_coherence OctonionAlgebra.

  Definition octonionic_flexibility (x y : Sphere@{Set} 7)
    : m (m x y) x = m x (m y x)
    := suspension_flexibility (psphere@{Set} 6) m L R x y.

  Definition octonionic_left_alternative (x y : Sphere@{Set} 7)
    : m (m x x) y = m x (m x y)
    := suspension_left_alternative (psphere@{Set} 6) m L R accepted_unit_seam x y.
  Definition octonionic_right_alternative (x y : Sphere@{Set} 7)
    : m (m y x) x = m y (m x x)
    := (suspension_left_alternative (psphere@{Set} 6) (fun a b => m b a)
         R L accepted_unit_seam^ x y)^.

  Definition octonionic_moufang_first_unit (y z : Sphere@{Set} 7)
    : m (m e y) (m z e) = m e (m (m y z) e)
    := ap011 m (L y) (R z) @ (R (m y z))^ @ (L (m (m y z) e))^.
  Definition octonionic_moufang_middle_unit (x z : Sphere@{Set} 7)
    : m (m x e) (m z x) = m x (m (m e z) x)
    := ap (fun b => m b (m z x)) (R x) @ (ap (fun b => m x (m b x)) (L z))^.
  Definition octonionic_moufang_last_unit (x y : Sphere@{Set} 7)
    : m (m x y) (m e x) = m x (m (m y e) x)
    := ap (m (m x y)) (L x) @ octonionic_flexibility x y
       @ (ap (fun b => m x (m b x)) (R y))^.
End Octonionic.
