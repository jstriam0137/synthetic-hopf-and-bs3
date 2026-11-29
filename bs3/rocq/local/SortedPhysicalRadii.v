From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedFlagGraph SortedGraphRadii ThreeRayFlagMap ThreeRayGraphRelabel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedPhysicalRadii.
Module C:=ColoredCaps.ColoredCaps.
Module G:=CapGluing.CapGluing.
Local Notation source:=SortedFlagGraph.SortedFlagGraph.source.
Local Notation target:=SortedFlagGraph.SortedFlagGraph.target.
Local Notation forget:=SortedFlagGraph.SortedFlagGraph.forget.
Import ThreeRaySegments.ThreeRaySegments.
Section Cap.
Context `{Funext}{I S N A D:Type}(L:I->Type){hS:IsHSet S}{hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (lab:flag_vertex P->cap_label S)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t)))
                         (lab(flag_tgt P(flag_last P t))))
 (c:flag_vertex P->labels N A D)(adj:forall j,adjacent(c(flag_src P j))(c(flag_tgt P j))).
Local Notation K:=(C.sorted P lab edge face).
Local Notation elab:=(C.elab P lab).
Local Notation verts:=(C.all_labels lab).
Local Notation edges:=(C.all_labels elab).
Local Notation l:=(C.vl P lab).
Local Notation r:=(C.vr P lab edge).
Local Notation X:=(C.disk lab).
Local Notation Z:=(C.disk elab).
Local Notation a:=(C.al P lab).
Local Notation b:=(C.ar P lab edge).
Let cs:=source L lab edge face.
Let ct:=target L lab edge face.
Definition graph:=ThreeRayFlagMap.ThreeRayFlagMap.graph L c adj o forget L lab edge face.
Definition incident:=ThreeRayGraphRelabel.ThreeRayGraphRelabel.adjacency
 (flag_src P) (flag_tgt P) c adj (flag_src K) (flag_tgt K) verts edges cs ct.
Definition dart:=ThreeRayGraphRelabel.ThreeRayGraphRelabel.dart
 (flag_src P) (flag_tgt P) c adj (flag_src K) (flag_tgt K) verts edges cs ct.
Local Notation tag:=(c o verts).
Let vertex (v:flag_vertex K):graph(coeq v)=ray(tag v):=1.
Let step (j:flag_edge K):ap graph (cglue j) @ vertex(flag_tgt K j)=
 vertex(flag_src K j) @ segment _ _ (incident j):=equiv_p1_1q (dart j).
Context (pole:S->A+D)(ok:forall s v,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (pole s) (c(C.erase lab s v))).
Definition allowed (s:S)(v:C.zero lab+X s):ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (pole s)
   (tag(G.number_seed X s v)):=
 transport (ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (pole s))
    (ap c (C.erased_all lab s v))^ (ok s v).
Definition radial:=SortedGraphRadii.SortedGraphRadii.radial l r X Z a b tag incident graph vertex step pole allowed.
End Cap.
End SortedPhysicalRadii.
