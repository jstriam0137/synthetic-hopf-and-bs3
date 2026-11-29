From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
Require Import ClassExtensionData ClassExtensionFacts ExtensionWords BasedDoubleAction.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module ClassWordWitness.
Module E:=ClassExtensionData.ClassExtensionData.
Module F:=ClassExtensionFacts.ClassExtensionFacts.
Module L:=ExtensionWords.ExtensionWords.
Module W:=L.W.
Section Witness.
Context `{Univalence}(G:Group)(a c:G){I:Type}(words:I->W.word)
 (Y:pType)(ty:IsTrunc 2 Y).
Let BG:=pClassifyingSpace G.
Let classes:=Tr 0 (BG->Y).
Definition witness (z:classes)(d:I->second_loops(point Y)):=
 merely {f:BG->*Y & prod (tr (pointed_fun f)=z)
   {s:L.lifts (E.bundle G Y ty f) a c & forall i:I,
    {k:coeff (E.bundle G Y ty f) & prod (L.has s (words i) k) (carry_second (point_eq f) k=d i)}}}.
Context (rel:forall i,W.value a c (words i)=mon_unit)(cy:IsConnected (Tr 1) Y).
Definition exists_values (z:classes):merely {d:I->second_loops(point Y) & witness z d}.
Proof.
 revert z. simple refine (Trunc_ind _ _). intro f.
 pose proof (@merely_path_is0connected _ Y (@isconnected_pred 0 Y cy) (f bbase)(point Y)) as p.
 strip_truncations. pose (g:=Build_pMap f p:BG->*Y).
 pose proof (F.onto G Y ty f cy a) as u. pose proof (F.onto G Y ty f cy c) as v. strip_truncations.
 destruct u as [u hu],v as [v hv]. pose (e:=E.bundle G Y ty f).
 pose (s:=@L.Build_lifts G e a c u v hu hv).
 pose (k:=fun i:I=>fiber_at_unit e (L.read s (words i)) (L.over s (words i) @ rel i)).
 apply tr. exists (fun i=>carry_second p (k i).1). apply tr. exists g. split.
 - reflexivity.
 - exists s. intro i. exact ((k i).1;((k i).2^,idpath)).
Defined.
End Witness.
End ClassWordWitness.
