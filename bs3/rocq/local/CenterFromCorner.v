From HoTT Require Import Basics Types.
Require Import FlagCells SignedFlags Hemisphere.
Require FlagCenterRelabel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CenterFromCorner.
Section Region.
Context `{Univalence}{I S:Type}{set:IsHSet S}(L:I->Type).
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap(lab(flag_src P(flag_first P t)))(lab(flag_tgt P(flag_first P t)))
 (lab(flag_tgt P(flag_last P t))))(tag:flag_triangle P->S).
Local Notation witness:=(ColoredCaps.ColoredCaps.choice P lab edge face).
Local Notation flab:=(ColoredCaps.ColoredCaps.flab P lab edge face).
Local Definition at_label (s:S)(x:cap_label S)(h:ColoredCaps.ColoredCaps.fits (inl s) x)(t:S)(fixed:x=inl t):s=t.
Proof. destruct fixed^. exact (path_sum_inl _ h). Defined.
Section First.
Context (first:forall t,lab(flag_src P(flag_first P t))=inl(tag t)).
Definition first_color (t:flag_triangle P):flab t=tag t:=
 at_label (flab t) _ (fst (witness t).2) _ (first t).
Definition first_center {Y:Type}(center:S->Y):=
 FlagCenterRelabel.FlagCenterRelabel.from_label L hv lab edge face tag first_color center.
End First.
Section Last.
Context (last:forall t,lab(flag_tgt P(flag_last P t))=inl(tag t)).
Definition last_color (t:flag_triangle P):flab t=tag t:=
 at_label (flab t) _ (snd (snd (witness t).2)) _ (last t).
Definition last_center {Y:Type}(center:S->Y):=
 FlagCenterRelabel.FlagCenterRelabel.from_label L hv lab edge face tag last_color center.
End Last.
End Region.
End CenterFromCorner.
