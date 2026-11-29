From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere.
Require SortedPhysicalRadii SortedRimCone.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedRadiusEdge.
Local Notation lifting:=ConeBoundaryRestriction.ConeBoundaryRestriction.whisker_edge.
(** Keep the unit gauges of the actual sorted presentation. *)
Definition lifted {Y:Type}{x y u v:Y}{p q:x=y}(h:p=q)(a:x=u)(b:y=v)(w:u=v)
 (tile:q @ b=a @ w):p @ (1 @ b)=(1 @ a) @ w:=
 concat_p_pp _ _ _ @ whiskerR (equiv_p1_1q h) _ @ concat_pp_p _ _ _ @
 (whiskerL _ tile @ concat_p_pp _ _ _).
Definition split {Y:Type}{x y u v:Y}{p q r:x=y}(h:p=q)(k:q=r)(a:x=u)(b:y=v)(w:u=v)
 (tile:r @ b=a @ w):
 lifted (h @ k) a b w tile=whiskerR h (1 @ b) @ lifted k a b w tile.
Proof. destruct h. refine (ap (fun t=>lifted t a b w tile) (concat_1p k) @ _).
 exact (concat_1p _)^. Defined.
Definition fuse {X Y B T:Type}(g:X->Y)(h:Y->B)(f:B->T){x y:X}(p:x=y)
 (q:g x=g y)(i:ap g p=q)(r:h(g x)=h(g y))(j:ap h q=r)
 {u v:T}(a:f(h(g x))=u)(b:f(h(g y))=v)(w:u=v)(seg:f(h(g x))=f(h(g y)))
 (read:ap f r=seg)(tile:seg @ b=a @ w):
 lifting g (f o h) p q i (1@a) (1@b) w
   (lifted (ap_compose h f q @ ap (ap f) j @ read) a b w tile)=
 lifting (h o g) f p r (ap_compose g h p @ ap (ap h) i @ j) (1@a)(1@b) w
   (lifted read a b w tile).
Proof.
 exact (whiskerL _ (split (ap_compose h f q @ ap (ap f) j) read a b w tile)
 @ SortedRimCone.SortedRimCone.twice g h f p q i r j (1@a)(1@b) w (lifted read a b w tile)).
Defined.
Local Notation ray:=ThreeRaySegments.ThreeRaySegments.ray.
Local Notation labels:=ThreeRaySegments.ThreeRaySegments.labels.
Local Notation near:=ThreeRaySegments.ThreeRaySegments.adjacent.
Local Notation seg:=ThreeRaySegments.ThreeRaySegments.segment.
Local Notation node:=ThreeRayConeData.ThreeRayConeData.node.
Local Notation dr:=SortedPhysicalRadii.SortedPhysicalRadii.graph.
Local Notation incident:=SortedPhysicalRadii.SortedPhysicalRadii.incident.
Local Notation src:=SortedFlagGraph.SortedFlagGraph.source.
Local Notation tgt:=SortedFlagGraph.SortedFlagGraph.target.
Section Flags.
Context `{Funext}{I S N A D:Type}(L:I->Type){hS:IsHSet S}.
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
Definition shifted(e:flag_edge K):@coeq _ _ (flag_src P) (flag_tgt P) (verts(flag_src K e))=coeq(verts(flag_tgt K e)):=
 ap coeq (sx e) @ cglue(edges e) @ ap coeq (sy e)^.
Let beta e:ap forget(cglue e)=shifted e:=functor_coeq_beta_cglue edges verts sx sy e.
Let rd e:ap raw(shifted e)=seg _ _ (j e):=
 ThreeRayGraphRelabel.ThreeRayGraphRelabel.read_edge (flag_src P)(flag_tgt P) color adj (edges e)(sx e)(sy e).
Definition word s (e:_):map s (coeq(left s e))=map s (coeq(right s e)).
Proof. destruct e as [e|e];[exact (shifted(inl e))|exact (shifted(inr(s;e)))]. Defined.
Definition boundary s e:ap forget(CapGluing.CapGluing.drawn_edge l r X Z a b s e)=word s e.
Proof. destruct e as [e|e];[exact (beta(inl e))|exact (beta(inr(s;e)))]. Defined.
Definition reading s e:ap raw(word s e)=seg _ _ (inc s e).
Proof. destruct e as [e|e];[exact (rd(inl e))|exact (rd(inr(s;e)))]. Defined.
Definition edge_path s e:ap (map s)(cglue e)=word s e:=
 ap_compose (Icap s) forget _ @ ap (ap forget) (CapGluing.CapGluing.boundary_edge l r X Z a b s e) @ boundary s e.
Local Notation small_edge s e:=(OuterConeContraction.OuterConeContraction.segment _ _ (ThreeRayConeData.ThreeRayConeData.wire _ _ (inc s e))).
Definition outer s e:=lifted (reading s e) (node _) (node _) (small_edge s e)
   (ThreeRayConeData.ThreeRayConeData.segment_image _ _ (inc s e)).
Local Notation actual:=(SortedGraphRadii.SortedGraphRadii.dart l r X Z a b tag j chart
 (fun _=>1) (fun e=>equiv_p1_1q (SortedPhysicalRadii.SortedPhysicalRadii.dart L lab ed fa color adj e))).
Definition reduction s e:actual s e=
 lifting (map s) raw (cglue e) (word s e) (edge_path s e) (mynode s (left s e)) (mynode s (right s e))
    (small_edge s e) (outer s e).
Proof.
 destruct e as [e|e].
 - exact (fuse (Icap s) forget raw (cglue(inl e)) _ (CapGluing.CapGluing.boundary_edge l r X Z a b s (inl e)) _ (beta(inl e))
   (node _) (node _) _ _ (rd(inl e)) (ThreeRayConeData.ThreeRayConeData.segment_image _ _ (j(inl e)))).
 - exact (fuse (Icap s) forget raw (cglue(inr e)) _ (CapGluing.CapGluing.boundary_edge l r X Z a b s (inr e)) _ (beta(inr(s;e)))
   (node _) (node _) _ _ (rd(inr(s;e))) (ThreeRayConeData.ThreeRayConeData.segment_image _ _ (j(inr(s;e))))).
Defined.
End Flags.
End SortedRadiusEdge.
