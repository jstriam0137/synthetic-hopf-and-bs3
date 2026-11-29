From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells Hemisphere.
Require SortedFaceCondition CenterFromCorner.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberFaceWitness.
Import ThreeRaySegments.ThreeRaySegments.
Local Notation boundary:=SortedPhysicalComparison.SortedPhysicalComparison.boundary_condition.
Local Notation rank:=CapFlagCarriers.CapFlagCarriers.rank_vertex.
Local Notation allowed:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Section Flag.
Context `{Univalence}{I N A D:Type}(L:I->Type){hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(one:IsTrunc 1 (FlagCells.flag_graph P)).
Section Square.
Context (key:IsHSet A)(lab:flag_vertex P->cap_label A)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t))) (lab(flag_tgt P(flag_last P t))))
 (c:flag_vertex P->labels N A D)(adj:forall e,adjacent(c(flag_src P e))(c(flag_tgt P e)))
 (ok:forall s v,allowed (inl s) (c(ColoredCaps.ColoredCaps.erase lab s v)))
 (n:flag_triangle P->N)(a:flag_triangle P->A)(d:flag_triangle P->D)
 (bounds:forall t k,bound (n t) (a t) (d t) (c(rank L t k)))
 (apex:forall t,lab(flag_tgt P(flag_last P t))=inl(a t)).
Let center (s:A):= @joinr N (Join A D) (@joinl A D s).
Let radius:=@PolarChamberDrawings.PolarChamberDrawings.axial I N A D L hA hD c adj n a d bounds.
Let faces:=@CenterFromCorner.CenterFromCorner.last_center H I A key L hv lab edge face a apex _ center.
Definition axial:@boundary H I A N A D L key hA hD hv lab edge face c adj inl ok (center o a) radius faces.
Proof.
 unfold faces. destruct (path_ishprop hA key).
 exact (@SortedFaceCondition.SortedFaceCondition.axial H I N A D L hA hD hv one lab edge face c adj ok n a d bounds
 (fun s k=>(CenterFromCorner.CenterFromCorner.last_color L lab edge face a apex k.1)^ @ k.2)).
Defined.
End Square.
Section Hexagon.
Context (key:IsHSet D)(lab:flag_vertex P->cap_label D)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t))) (lab(flag_tgt P(flag_last P t))))
 (c:flag_vertex P->labels N A D)(adj:forall e,adjacent(c(flag_src P e))(c(flag_tgt P e)))
 (ok:forall s v,allowed (inr s) (c(ColoredCaps.ColoredCaps.erase lab s v)))
 (n:flag_triangle P->N)(a:flag_triangle P->A)(d:flag_triangle P->D)
 (bounds:forall t k,bound (n t) (a t) (d t) (c(rank L t k)))
 (apex:forall t,lab(flag_src P(flag_first P t))=inl(d t)).
Let center (s:D):= @joinr N (Join A D) (@joinr A D s).
Let radius:=@PolarChamberDrawings.PolarChamberDrawings.diagonal I N A D L hA hD c adj n a d bounds.
Let faces:=@CenterFromCorner.CenterFromCorner.first_center H I D key L hv lab edge face d apex _ center.
Definition diagonal:@boundary H I D N A D L key hA hD hv lab edge face c adj inr ok (center o d) radius faces.
Proof.
 unfold faces. destruct (path_ishprop hD key).
 exact (@SortedFaceCondition.SortedFaceCondition.diagonal H I N A D L hA hD hv one lab edge face c adj ok n a d bounds
 (fun s k=>(CenterFromCorner.CenterFromCorner.first_color L lab edge face d apex k.1)^ @ k.2)).
Defined.
End Hexagon.
End Flag.
End ChamberFaceWitness.
