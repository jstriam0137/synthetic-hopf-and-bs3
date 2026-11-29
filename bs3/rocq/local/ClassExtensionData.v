From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
Require ClassExtension.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Record extension_data (B:Group) := {
  total : Group;
  coeff : AbGroup;
  vert : GroupHomomorphism coeff total;
  proj : GroupHomomorphism total B;
  fiber_at_unit : forall g,proj g=mon_unit -> {v:coeff & vert v=g};
  is_central : forall v g,vert v*g=g*vert v;
  over_unit : forall v,proj(vert v)=mon_unit
}.
Arguments total {B} _.
Arguments coeff {B} _.
Arguments vert {B} _.
Arguments proj {B} _.
Arguments fiber_at_unit {B} _.
Arguments is_central {B} _.
Arguments over_unit {B} _.
Module ClassExtensionData.
Module E:=ClassExtension.ClassExtension.
Section Bundle.
Context `{Univalence}(B:Group)(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace B->Z).
Definition bundle : extension_data B := Build_extension_data B
 (E.total_group B Z hz f) (E.coefficient_group B Z hz f)
 (E.vertical B Z hz f) (E.project B Z hz f) (E.kernel B Z hz f)
 (E.central B Z hz f) (E.vertical_projects B Z hz f).
Definition section_to_null (s:{h:GroupHomomorphism B (total bundle) & forall g,proj bundle(h g)=g}):
 forall y,f bbase=f y:=E.section_null B Z hz f s.1 s.2.
End Bundle.
End ClassExtensionData.
