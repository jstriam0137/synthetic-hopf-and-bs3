From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Spheres.
Require Import ProjectivePlane.
Require CDProjectiveRotations CDEulerUniformSquare CDCanonicalPanel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDEulerUniformSpecialization.
Module U:=CDEulerUniformSquare.CDEulerUniformSquare.
Module D:=CDCanonicalPanel.CDCanonicalPanel.
Module R:=CDProjectiveRotations.CDProjectiveRotations.
Local Notation J:=Join@{Set Set Set}.
Local Notation O2:=two_point_origin@{Set Set Set _}.
Section Comparison.
Context `{Univalence}.
Definition diagonal (A:Type@{Set})(s:Susp@{Set} A):D.square s:=
  U.longitude A A (equiv_idmap A) s.
Definition change_coordinates (A B:Type@{Set})(e:A<~>B)(s:Susp A):
  diagonal A s=U.longitude A B e s.
Proof. revert B e. srapply equiv_induction. reflexivity. Defined.
Definition actual_longitude (s:Sphere@{Set} 1):D.square s:=
  U.longitude (Sphere 0) Bool equiv_S0_Bool s.
Definition actual_coordinate (s:Sphere@{Set} 1):
  diagonal (Sphere 0) s=actual_longitude s :=
  change_coordinates (Sphere 0) Bool equiv_S0_Bool s.

Local Opaque R.square_sweep join_assoc_nat functor2_join functor_join_idmap.
Definition actual_sweep (z:J Bool (J Bool Bool)):
  U.sweep Bool z= R.Xsweep O2 z.
Proof. unfold U.sweep,R.Xsweep. reflexivity. Defined.
End Comparison.
End CDEulerUniformSpecialization.
