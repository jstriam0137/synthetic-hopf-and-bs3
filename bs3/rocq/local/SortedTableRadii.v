From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require UnitConeGauges ChamberEdgeTables.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedTableRadii.
Local Notation wire:=OuterConeContraction.OuterConeContraction.wire.
Local Notation oseg:=OuterConeContraction.OuterConeContraction.segment.
Local Notation oc:=OuterConeContraction.OuterConeContraction.section.
Local Notation chart_data:=OuterConeContraction.OuterConeContraction.permits.
Local Notation labels:=ThreeRaySegments.ThreeRaySegments.labels.
Local Notation near:=ThreeRaySegments.ThreeRaySegments.adjacent.
Local Notation node:=ThreeRayConeData.ThreeRayConeData.node.
Local Notation dr:=SortedPhysicalRadii.SortedPhysicalRadii.graph.
Local Notation incident:=SortedPhysicalRadii.SortedPhysicalRadii.incident.
Local Notation src:=SortedFlagGraph.SortedFlagGraph.source.
Local Notation tgt:=SortedFlagGraph.SortedFlagGraph.target.
Local Notation Cwire:=ThreeRayConeData.ThreeRayConeData.wire.
Local Notation actual_wire:=SortedGraphRadii.SortedGraphRadii.dart.
Local Notation gauge:=UnitConeGauges.UnitConeGauges.change.
Section Flags.
Context `{Funext}{I S N A D:Type}(L:I->Type){hS:IsHSet S}{hA:IsHSet A}{hD:IsHSet D}.
Local Notation P:=(signed_axis_presentation I L).
Context (lab:flag_vertex P->cap_label S)(ed:forall i,compatible(lab(flag_src P i))(lab(flag_tgt P i)))
 (fa:forall t,meets_cap(lab(flag_src P(flag_first P t)))(lab(flag_tgt P(flag_first P t)))(lab(flag_tgt P(flag_last P t))))
 (color:flag_vertex P->labels N A D)(adj:forall e,near(color(flag_src P e))(color(flag_tgt P e))).
Local Notation K:=(ColoredCaps.ColoredCaps.sorted P lab ed fa).
Local Notation X:=(ColoredCaps.ColoredCaps.disk lab).
Local Notation elab:=(ColoredCaps.ColoredCaps.elab P lab).
Local Notation Z:=(ColoredCaps.ColoredCaps.disk elab).
Local Notation l:=(ColoredCaps.ColoredCaps.vl P lab).
Local Notation r:=(ColoredCaps.ColoredCaps.vr P lab ed).
Local Notation a:=(ColoredCaps.ColoredCaps.al P lab).
Local Notation b:=(ColoredCaps.ColoredCaps.ar P lab ed).
Local Notation verts:=(ColoredCaps.ColoredCaps.all_labels lab).
Local Notation edges:=(ColoredCaps.ColoredCaps.all_labels elab).
Local Notation tag:=(color o verts).
Local Notation Icap:=(CapGluing.CapGluing.include_cap_graph l r X Z a b).
Local Notation raw:=(ThreeRayFlagMap.ThreeRayFlagMap.graph L color adj).
Local Notation forget:=(SortedFlagGraph.SortedFlagGraph.forget L lab ed fa).
Local Notation chart:=(dr L lab ed fa color adj).
Local Notation j:=(incident L lab ed fa color adj).
Local Notation left s:=(CapGluing.CapGluing.start l (a s)).
Local Notation right s:=(CapGluing.CapGluing.finish r (b s)).
Local Notation Gs s:=(CapGluing.CapGluing.unsorted_cap l r X Z a b s).
Local Notation map s:=(forget o Icap s).
Local Notation cc s:=(tag o CapGluing.CapGluing.number_seed X s).
Local Notation inc s:=(SortedGraphRadii.SortedGraphRadii.incident l r X Z a b tag j s).
Local Notation mynode s v:=(1 @ node (cc s v)).
Let sx:=src L lab ed fa.
Let sy:=tgt L lab ed fa.

Let flags s:=verts o CapGluing.CapGluing.number_seed X s.
Let observed s e:=edges(CapGluing.CapGluing.subedge Z s e).
Definition entry s (e:_):flags s (left s e)=flag_src P (observed s e).
Proof. destruct e as [e|e];[exact (sx(inl e))|exact (sx(inr(s;e)))]. Defined.
Definition exit s (e:_):flags s (right s e)=flag_tgt P (observed s e).
Proof. destruct e as [e|e];[exact (sy(inl e))|exact (sy(inr(s;e)))]. Defined.
Definition table s:ChamberEdgeTables.ChamberEdgeTables.table (flag_src P)(flag_tgt P)(left s)(right s):=
 (flags s;(observed s;(entry s,exit s))).
Definition view (s:S):ChamberEdgeTables.ChamberEdgeTables.view (flag_src P)(flag_tgt P)(left s)(right s)(table s).
Proof.
 exists (map s). exists (fun _=>1). intros [e|e].
 - exact (SortedRadiusEdge.SortedRadiusEdge.edge_path L lab ed fa s (inl e)).
 - exact (SortedRadiusEdge.SortedRadiusEdge.edge_path L lab ed fa s (inr e)).
Defined.
Local Notation zone s z:=(ThreeRayConeData.ThreeRayConeData.tag (cc s z)).
Local Notation inside s:=(raw o map s).
Local Notation tab s:=(ChamberEdgeTables.ChamberEdgeTables.interpretation
 (flag_src P)(flag_tgt P) color adj (left s)(right s)(table s)(view s)).
Let nt s:=ThreeRayGraphRelabel.ThreeRayGraphRelabel.adjacency (flag_src P)(flag_tgt P) color adj
 (left s)(right s) (flags s)(observed s)(entry s)(exit s).
Context (s:S)(p:A+D)(ok:forall z,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed p (cc s z)).
Let W z:=ThreeRayConeData.ThreeRayConeData.weight p (cc s z) (ok z).
Let q:=ThreeRayConeData.ThreeRayConeData.angle p.
Let datum (e:_):={w:wire (zone s (left s e))(zone s (right s e)) &
 ((ap (inside s) (cglue e) @ mynode s (right s e)=mynode s (left s e) @ oseg _ _ w)*
   chart_data q _ _ w (W(left s e))(W(right s e)))%type}.
Let actual:=actual_wire l r X Z a b tag j chart (fun _=>1)
  (fun e=>equiv_p1_1q (SortedPhysicalRadii.SortedPhysicalRadii.dart L lab ed fa color adj e)) s.
Let old (e:_):datum e:=(Cwire _ _ (inc s e);(actual e,
 ThreeRayConeData.ThreeRayConeData.lawful p _ _ (inc s e) (ok _) (ok _))).
Let canonical (e:_):datum e:=(Cwire _ _ (nt s e);
 (gauge (ap (inside s) (cglue e)) (concat_1p (node _))^ (concat_1p (node _))^ _ ((tab s).2.2 e),
 ThreeRayConeData.ThreeRayConeData.lawful p _ _ (nt s e) (ok _) (ok _))).
Let direct_h (e:_):=
 ap_compose (map s) raw (cglue e) @ ap (ap raw) (SortedRadiusEdge.SortedRadiusEdge.edge_path L lab ed fa s e).
Let unital e:=UnitConeGauges.UnitConeGauges.unital
 (node(cc s (left s e))) (node(cc s (right s e))) _
 (direct_h e) (SortedRadiusEdge.SortedRadiusEdge.reading L lab ed fa color adj s e)
 (ThreeRayConeData.ThreeRayConeData.segment_image _ _ (inc s e)).
Let normal e:=SortedRadiusEdge.SortedRadiusEdge.reduction L lab ed fa color adj s e @ unital e.
Let revised (e:_):datum e:=(Cwire _ _ (inc s e);
 (gauge (ap (inside s) (cglue e)) (concat_1p(node _))^ (concat_1p(node _))^ _
  (whiskerR (direct_h e) _ @
   (whiskerR (SortedRadiusEdge.SortedRadiusEdge.reading L lab ed fa color adj s e) _ @
    ThreeRayConeData.ThreeRayConeData.segment_image _ _ (inc s e))),
 ThreeRayConeData.ThreeRayConeData.lawful p _ _ (inc s e) (ok _) (ok _))).
Definition changed (e:_):old e=revised e :=
 ap (fun d=>(Cwire _ _ (inc s e);(d,ThreeRayConeData.ThreeRayConeData.lawful p _ _ (inc s e) (ok _) (ok _))):datum e)
 (normal e).
Local Opaque ThreeRayConeData.ThreeRayConeData.lawful ThreeRayConeData.ThreeRayConeData.segment_image
 ThreeRayGraphRelabel.ThreeRayGraphRelabel.read_edge ThreeRayConeData.ThreeRayConeData.wire
 .
Definition on_edge:forall e,old e=canonical e.
Proof.
 intro e. refine (changed e @ _). destruct e as [e|e];reflexivity.
Defined.
Let assemble (d:forall e,datum e):forall z,inside s z=joinr q:=
 oc (left s)(right s) (fun x=>zone s x) (fun e=>(d e).1) (inside s) (fun x=>mynode s x)
 (fun e=>fst (d e).2) (q;(W;fun e=>snd (d e).2)).
Definition section: ThreeRayConeData.ThreeRayConeData.radial (left s)(right s) (cc s) (inc s) (inside s)
 (fun x=>mynode s x) actual p ok = ChamberEdgeTables.ChamberEdgeTables.radius (flag_src P)(flag_tgt P)
 color adj (left s)(right s)(table s;view s) p ok.
Proof.
 refine (ap assemble (path_forall _ _ on_edge) @ _).
 exact (UnitConeGauges.UnitConeGauges.sections (left s)(right s) (fun x=>zone s x)
  (fun e=>Cwire _ _ (nt s e)) (inside s) (fun x=>node (cc s x)) (tab s).2.2
  (ThreeRayConeData.ThreeRayConeData.cone (left s)(right s) (cc s)(nt s) p ok)
  (fun x=>mynode s x) (fun x=>(concat_1p _)^)).
Defined.
End Flags.
End SortedTableRadii.
