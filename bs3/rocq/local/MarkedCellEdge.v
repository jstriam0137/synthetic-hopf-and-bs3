From HoTT Require Import Basics Types HSet.
From HoTT.Colimits Require Import GraphQuotient.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells Hemisphere.
Require MarkedCellChoices.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedCellEdge.
Section Choices.
Context `{Univalence}{I S A:Type}(L:I->Type).
Local Notation P:=(signed_axis_presentation I L).
Context (lab:flag_vertex P->cap_label S).
Let edges:=forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)).
Context (edge other:edges)
 (face:forall t,meets_cap (lab(flag_src P (flag_first P t))) (lab(flag_tgt P (flag_first P t))) (lab(flag_tgt P (flag_last P t)))).
Context (j:Join Bool A<~>equator_graph lab)(v:Bool->equator_nodes lab)(physical:Bool->flag_vertex P)
 (located:forall b,(v b).1=physical b)(angle:forall b,gq(v b)=j(joinl b)).
Local Notation cell s h e:=(@ExplicitVertexCoordinates.ExplicitVertexCoordinates.cell H I S A s L h lab e face j v physical located angle).
Definition same (s t:IsHSet S)(h k:IsHSet (flag_vertex P)):cell s h edge=cell t k other.
Proof.
 refine (MarkedCellChoices.MarkedCellChoices.change L lab edge face j v physical located angle s t h k @ _).
 refine (ap (fun e=>cell t k e) _). apply path_forall. intro e. simple refine (@path_ishprop _ _ _ _).
 destruct (lab (flag_src P e)),(lab(flag_tgt P e));exact _.
Defined.
End Choices.
End MarkedCellEdge.
