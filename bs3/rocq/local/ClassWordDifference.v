From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
Require Import ClassExtensionData ClassExtensionMorphism ExtensionWords ClassWordWitness
 ProductClassLift BasedDoubleAction ProductDoubleLoops DoubleDifference.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module ClassWordDifference.
Module J:=ClassWordWitness.ClassWordWitness.
Module P:=ProductClassLift.ProductClassLift.
Module M:=ClassExtensionMorphism.ClassExtensionMorphism.
Module E:=M.E.
Module L:=ExtensionWords.ExtensionWords.
Module W:=L.W.
Section Difference.
Context `{Univalence}(G:Group)(a c:G){I:Type}(words:I->W.word)
 (rel:forall i,W.value a c (words i)=mon_unit)
 (Z:pType)(ty:IsTrunc 2 (loops Z))(cy:IsConnected (Tr 1) (loops Z)).
Local Existing Instance ty.
Let Y:=loops Z.
Let BG:=pClassifyingSpace G.
Let base:=point Z.
Let cl:=Tr 0 (BG->Y).
Let witness:=J.witness G a c words Y ty.
Definition subtract (x y:cl):cl:=Trunc_rec (fun f:BG->Y=>
 Trunc_rec (fun h:BG->Y=>tr(fun b=>difference base (f b,h b))) y) x.
Definition subtract_witness (x y:cl)(u v:I->second_loops(point Y))
 (hx:witness x u)(hy:witness y v):witness (subtract x y) (fun i=>(u i)^ @ v i).
Proof.
 strip_truncations. destruct hx as [f [qx [s hs]]],hy as [h [qy [t ht]]].
 destruct qx,qy.
 pose (pair:=fun b:BG=>(f b,h b)).
 pose (plus:=difference base).
 pose (K:=(Y*Y)%type).
 pose (tk:=(_:IsTrunc 2 K)).
 pose (m:=M.postcomposition G tk ty pair plus).
 pose proof (P.joint_words G ty ty cy cy f h a c s t) as j. strip_truncations.
 destruct j as [l hl].
 pose (p:=ap plus (path_prod' (point_eq f)(point_eq h))).
 apply tr. exists (@Build_pMap BG Y (plus o pair) p). split. 1:reflexivity.
 exists (L.image m l). intro i.
 destruct (hs i) as [s' [ws es]],(ht i) as [t' [wt et]].
 pose (uv:=pair_double (f bbase)(h bbase) s' t').
 exists (map_coeff m uv). split.
 - exact (L.image_has m l (words i) uv (hl (words i) s' t' (rel i) ws wt)).
 - exact (difference_at base (point_eq f)(point_eq h) s' t' @ ap011 (fun j k=>j^ @ k) es et).
Defined.
End Difference.
End ClassWordDifference.
