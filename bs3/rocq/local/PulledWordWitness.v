From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.WildCat Require Import Core.
Require Import ClassExtensionData ClassExtensionMorphism ExtensionWords ClassWordWitness RestrictionWordValues BasedDoubleAction.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module PulledWordWitness.
Module J:=ClassWordWitness.ClassWordWitness.
Module L:=ExtensionWords.ExtensionWords.
Module W:=L.W.
Module R:=RestrictionWordValues.RestrictionWordValues.
Module E:=ClassExtensionData.ClassExtensionData.
Section Pull.
Context `{Univalence}{G Q:Group}(j:GroupHomomorphism G Q)(a c:G){I:Type}(word:I->W.word)
 (rel:forall i,W.value a c (word i)=mon_unit)
 (Y:pType)(ty:IsTrunc 2 Y)(cy:IsConnected (Tr 1) Y)(f:pClassifyingSpace Q->*Y).
Let e:=E.bundle Q Y ty f.
Context (s:L.lifts e (j a)(j c))(d:I->coeff e)(ok:forall i,L.has s (word i)(d i)).
Let F:=fmap pClassifyingSpace j.
Let pull:=@Build_pMap (pClassifyingSpace G) Y (f o F) (point_eq f).
Definition pulled:J.witness G a c word Y ty (tr (pointed_fun pull)) (fun i=>carry_second (point_eq f)(d i)).
Proof.
 pose proof (R.signed_restrictions j ty cy f a c s) as k. strip_truncations. destruct k as [v hv].
 apply tr. exists pull. split. 1:reflexivity. exists v. intro i.
 exists (d i). split. 1:exact (hv (word i) (d i) (rel i)(ok i)). reflexivity.
Defined.
End Pull.
End PulledWordWitness.
