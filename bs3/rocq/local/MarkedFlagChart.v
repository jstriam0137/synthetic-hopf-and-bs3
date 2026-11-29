From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout GraphQuotient.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells Hemisphere.
Require ExplicitVertexCoordinates LabeledDrawingNormal NormalTagFromColor MarkedGeometricComparison.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedFlagChart.
Import ThreeRaySegments.ThreeRaySegments.
Local Notation include:=ThreeRayRim.ThreeRayRim.include.
Local Notation node:=ThreeRayRim.ThreeRayRim.node.
Local Notation label:=ThreeRayRim.ThreeRayRim.label.
Local Notation see:=IncidenceFans.IncidenceFans.ray.
Local Notation maps:=MarkedCoordinateMaps.MarkedCoordinateMaps.maps.
Local Notation compare:=MarkedCoordinateMaps.MarkedCoordinateMaps.compare.
Section Flag.
Context `{Univalence}{I S V A D:Type}{hS:IsHSet S}{hV:IsHSet V}{hA:IsHSet A}{hD:IsHSet D}(L:I->Type).
Local Notation P:=(signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e)))
 (face:forall t,meets_cap (lab(flag_src P(flag_first P t))) (lab(flag_tgt P(flag_first P t))) (lab(flag_tgt P(flag_last P t)))).
Context (j:Join Bool V<~>equator_graph lab)(v:Bool->equator_nodes lab)(phys:Bool->flag_vertex P)
 (located:forall b,(v b).1=phys b)(ang:forall b,gq(v b)=j(joinl b)).
Let polar:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.cell L hv lab edge face j v phys located ang.
Let raw:=SignedExplicitDisks.SignedExplicitDisks.chart L hv lab edge face.
Let read:=j^-1 o CapEquator.CapEquator.equator_equiv hv lab edge.
Let cell:=functor_join (idmap:S->S) read.
Local Notation point:=(ColoredCaps.ColoredCaps.flag_point P).
Local Notation src:=(point o phys).
Local Notation vertex:=(CapComparisonVertex.CapComparisonVertex.on_equator L hv lab edge face).
Let origin (b:Bool):=ap point (located b).
Let pre (b:Bool):=ap cell (ap raw (origin b)^ @ vertex (v b)).
Context (side:V->A+D)(change:Join Bool (Join S V)->space Bool A D).
Let out:=change o (equiv_trijoin_twist Bool S V)^-1.

Context (rim:forall z,include side z=out(joinr z)).
(* The normal action of both coordinate changes is judgmentally the identity.
   Expose it here as a map of endpoint paths to keep the statement generic. *)
Local Notation target:=(fun b:Bool=>out(joinr(joinl b))).
Context (color:flag_vertex P->labels Bool A D)
 (adj:forall k,adjacent(color(flag_src P k))(color(flag_tgt P k)))
 (center:flag_triangle P->space Bool A D).
Let graph:=ThreeRayFlagMap.ThreeRayFlagMap.graph L color adj.
Context (radius:forall t z,graph(FlagCells.boundary_loop P(t,z))=center t).
Let paint:=GluedPolarDrawings.GluedPolarDrawings.filling (FlagCells.boundary_loop P) graph center radius.
Context (normal_color:forall b,color(phys b)=inl b)(fixed:forall b,@joinl Bool (Join A D) b=target b)
 (fixes:forall b,rim(joinl b)=fixed b)(mark:forall b,paint(src b)=target b)
 (mark_at:forall b,ap ray (normal_color b) @ fixed b=mark b).
Let marked:maps src target:=(paint;mark).
Let mixed:=MarkedPolarCells.MarkedPolarCells.cell src (idmap:Bool->Bool) change polar.
Context (code:forall x:equator_nodes lab,{k:Bool+V & read(coeq x)=see k})
 (hit:forall x,color x.1=label side (code x).1).
Let tag b:=(code(v b)).1.
Let at_mark (b:Bool):tag b=inl b:=NormalTagFromColor.NormalTagFromColor.at_mark color side
 (located b) (tag b) b (hit(v b)) (normal_color b).
Definition gauges:=forall b,{n:tag b=inl b & polar.2 b=pre b @ ap joinr ((code(v b)).2 @ ap see n)}.
Let edge_mark x:=ap ray (hit x) @ node side (code x).1.
Let actual:=out o cell.
Context (h:paint==actual o raw)
 (on_nodes:forall x,h(point x.1) @ ap actual (vertex x)=
 ((edge_mark x @ (ap (include side) (code x).2)^) @ rim(read(coeq x)))).
Definition proves (g:gauges):compare marked mixed.
Proof.
 refine (MarkedGeometricComparison.MarkedGeometricComparison.compares point phys (fun b=>(v b).1)
  located raw read change polar marked (fun _=>1) side rim (fun b=>coeq(v b)) (fun b=>vertex(v b))
  tag (fun b=>(code(v b)).2) at_mark (fun b=>edge_mark(v b)) _ _ h (fun b=>on_nodes(v b))).
 - intro b. rewrite fixes.
   refine (whiskerR (LabeledDrawingNormal.LabeledDrawingNormal.normal L color adj center radius side (located b)
       (tag b) b (hit(v b)) (at_mark b) (normal_color b)) _ @ concat_pp_p _ _ _ @ whiskerL _ (mark_at b)).
 - intro b. destruct (g b) as [n calc].
   refine (calc @ _ @ (concat_1p _)^).
   exact (ap (fun t=>pre b @ ap joinr ((code(v b)).2 @ ap see t)) (path_ishprop n (at_mark b))).
Defined.
End Flag.
End MarkedFlagChart.
