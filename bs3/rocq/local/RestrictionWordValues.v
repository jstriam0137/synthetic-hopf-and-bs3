From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import ClassExtensionData ClassExtensionMorphism ExtensionWords.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module RestrictionWordValues.
Module W:=ExtensionWords.ExtensionWords.
Module M:=ClassExtensionMorphism.ClassExtensionMorphism.
Module E:=M.E.
Definition reflects {G Q:Group}{x:extension_data G}{y:extension_data Q}{j:GroupHomomorphism G Q}
 (m:extension_map x y j)(inj:forall a b:coeff y,vert y a=vert y b->a=b)
 (cinj:forall a b:coeff x,map_coeff m a=map_coeff m b->a=b)
 (u:total x)(v:coeff x)(zero:proj x u=mon_unit)(h:map_lift m u=vert y(map_coeff m v)):
 u=vert x v.
Proof. destruct (fiber_at_unit x u zero) as [w t].
 exact (t^ @ ap (vert x) (cinj _ _ (inj _ _ ((map_vert m w)^ @ ap (map_lift m) t @ h)))).
Defined.
Section Pull.
Context `{Univalence}{G Q:Group}(j:GroupHomomorphism G Q){Z:Type}(hz:IsTrunc 2 Z)
 (sc:IsConnected (Tr 1) Z)(f:ClassifyingSpace Q -> Z).
Let m:=M.restriction j hz f.
Definition signed_restrictions:=W.lift_words m (M.restriction_lifts j hz f sc)
 (reflects m (E.E.vertical_injective Q Z hz f) (fun _ _ h=>h)).
End Pull.
End RestrictionWordValues.
