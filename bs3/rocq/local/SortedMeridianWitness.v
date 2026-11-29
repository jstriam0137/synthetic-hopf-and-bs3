From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedChartCriterion.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedMeridianWitness.
Import ThreeRaySegments.ThreeRaySegments.
Section Chart.
Context `{Univalence}{I S N A D:Type}(L:I->Type){hS:IsHSet S}{hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(one:IsTrunc 1 (FlagCells.flag_graph P))
 (lab:flag_vertex P->cap_label S)(edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t)))
                         (lab(flag_tgt P(flag_last P t))))
 (c:flag_vertex P->labels N A D)(adj:forall j,adjacent(c(flag_src P j))(c(flag_tgt P j)))
 (pole:S->A+D)(ok:forall s v,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (pole s) (c(ColoredCaps.ColoredCaps.erase lab s v))).
Local Notation elab:=(ColoredCaps.ColoredCaps.elab P lab).
Local Notation l:=(ColoredCaps.ColoredCaps.vl P lab).
Local Notation r:=(ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation X:=(ColoredCaps.ColoredCaps.disk lab).
Local Notation Z:=(ColoredCaps.ColoredCaps.disk elab).
Local Notation a:=(ColoredCaps.ColoredCaps.al P lab).
Local Notation b:=(ColoredCaps.ColoredCaps.ar P lab edge).
Local Notation fs:=(ColoredCaps.ColoredCaps.pole_faces P lab edge face).
Local Notation see:=(SortedPhysicalRadii.SortedPhysicalRadii.graph L lab edge face c adj).
Local Notation center:=(fun s=>@joinr N (Join A D) (ThreeRayConeData.ThreeRayConeData.angle (pole s))).
Local Notation rs:=(SortedPhysicalRadii.SortedPhysicalRadii.radial L lab edge face c adj pole ok).
Local Notation rim:=(SortedRimGeometry.SortedRimGeometry.rim l r X Z a b).
Context (post:Join S (Coeq l r)->space N A D)(at_pole:forall s,center s=post(joinl s))
 (h:forall x,see(rim x)=post(joinr x)).
Local Notation expected:=SortedChartCriterion.SortedChartCriterion.meridians.
Definition reconcile (otherA:IsHSet A)(otherD:IsHSet D):
 @expected I S N A D L hS otherA otherD lab edge face c adj pole ok post at_pole h ->
 @expected I S N A D L hS hA hD lab edge face c adj pole ok post at_pole h.
Proof. destruct (path_ishprop hA otherA), (path_ishprop hD otherD). exact idmap. Defined.
End Chart.
End SortedMeridianWitness.
