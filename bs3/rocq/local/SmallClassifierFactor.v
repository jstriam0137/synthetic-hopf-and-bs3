From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import ClassifyingSpace HomotopyGroup WhiteheadsPrinciple.
From HoTT.WildCat Require Import Core.
Require ChartClassifier.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SmallClassifierFactor.
Module C:=ChartClassifier.ChartClassifier.
Local Opaque C.classify.
Section Classification.
Context `{Univalence}(X:pType@{Set})(cx:IsConnected(Tr@{Set} 0) X){G:Group@{Set}}
 (e:GroupIsomorphism@{Set Set}(Pi1@{Set} X)G).
Let B:=pClassifyingSpace@{Set Set} G.
Let c:X->*B:=C.classify X cx e.
Let Y:=pTr 1 X:pType@{Set}.
Let t:=@ptr 1 X.
Let q:=Build_pMap (@Trunc_rec 1 X B _ c) (point_eq c):Y->*B.
Definition comparison:IsEquiv q.
Proof.
 apply(C.one_type_map (X:=Y)(Y:=B) (@isconnected_trunc X 0 1 cx) isconnected_classifyingspace _ _ q).
 snapply(cancelR_isequiv (C.pi t)).
 - exact(@isequiv_pi_connmap _ 1 _ _ t (conn_map_to_O (O:=Tr 1) X)).
 - apply(isequiv_homotopic' ((Build_Equiv _ _ (@grp_iso_g_pi1_bg _ G) _) oE Build_Equiv _ _ e _)).
   intro x. symmetry. refine((C.comp t q x)^ @ _).
   change (fmap Pi1 (q o* t) x=grp_iso_g_pi1_bg (e x)).
   refine(fmap2 Pi1 _ x @ C.action X cx e x).
   snapply Build_pHomotopy. 1: reflexivity.
   change(1=(1 @ point_eq c) @ (point_eq c)^). hott_simpl.
Defined.
Definition factor {T:Type}(ht:IsTrunc 1 T)(m:X->T):{g:B->T & g o c==m}.
Proof.
 pose(k:=Build_Equiv _ _ q comparison).
 pose(rec:=@Trunc_rec 1 X T ht m).
 exists(rec o k^-1). intro x. exact(ap rec (eissect k (tr x))).
Defined.
End Classification.
End SmallClassifierFactor.
