Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
Require Import ClassExtensionData.
Require BinaryExtensionObstruction.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module BinaryClassDetection.
Module S:=BinaryExtensionObstruction.BinaryExtensionObstruction.
Module E:=ClassExtensionData.ClassExtensionData.
Section Based.
Context (e:extension_data BinaryOctahedral.BinaryOctahedral.group)(a c:total e)(qa:proj e a=BinaryOctahedral.BinaryOctahedral.a)(qc:proj e c=BinaryOctahedral.BinaryOctahedral.c).
Definition obstruction:=@S.obstruction (coeff e) (total e) (vert e) (proj e) (fiber_at_unit e) a c qa qc.
Definition split_if_half (v:coeff e)(p:v*v=obstruction):=
 @S.split (coeff e) (total e) (vert e) (proj e) (fiber_at_unit e) a c qa qc
   (is_central e) (over_unit e) v p.
End Based.
Local Opaque E.bundle.
Section Cohomology.
Context `{Univalence}(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace BinaryOctahedral.BinaryOctahedral.group->Z).
Let e:=E.bundle BinaryOctahedral.BinaryOctahedral.group Z hz f.
Context (a c:total e)(qa:proj e a=BinaryOctahedral.BinaryOctahedral.a)(qc:proj e c=BinaryOctahedral.BinaryOctahedral.c).
Definition null_if_half (v:coeff e)(p:v*v=obstruction e a c qa qc):forall x,f bbase=f x :=
 E.section_to_null BinaryOctahedral.BinaryOctahedral.group Z hz f (split_if_half e a c qa qc v p).
End Cohomology.
End BinaryClassDetection.
