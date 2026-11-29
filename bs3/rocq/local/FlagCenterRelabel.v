From HoTT Require Import Basics Types.
Require Import SignedFlags FlagCells Hemisphere.
Require CapIncidenceLabels.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagCenterRelabel.
Section Centers.
Context `{Univalence}{I S:Type}{hs:IsHSet S}(L:I->Type).
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(lab:flag_vertex P->cap_label S)
 (ed:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (fc:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t)))
      (lab(flag_tgt P(flag_last P t)))).
Local Notation K:=(ColoredCaps.ColoredCaps.sorted P lab ed fc).
Local Notation p:=(ColoredCaps.ColoredCaps.sorted_eq P hv lab ed fc).
Local Notation chosen:=(ColoredCaps.ColoredCaps.flab P lab ed fc).
Context (tag:flag_triangle P->S)(agrees:chosen==tag){Y:Type}(center:S->Y).
Definition from_label (k:flag_triangle K):center(tag(transport flag_triangle p k))=center k.1:=
 ap (center o tag) (CapIncidenceLabels.CapIncidenceLabels.sorted_triangle L hv lab ed fc k)
 @ ap center ((agrees k.2.1)^ @ k.2.2).
End Centers.
End FlagCenterRelabel.
