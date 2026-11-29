From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require PhysicalNormalGauge MarkedPolarCells.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module MarkedGeometricComparison.
Local Notation maps:=MarkedCoordinateMaps.MarkedCoordinateMaps.maps.
Local Notation compare:=MarkedCoordinateMaps.MarkedCoordinateMaps.compare.
Local Notation ray:=ThreeRaySegments.ThreeRaySegments.ray.
Local Notation see:=IncidenceFans.IncidenceFans.ray.
Local Notation include:=ThreeRayRim.ThreeRayRim.include.
Local Notation label:=ThreeRayRim.ThreeRayRim.label.
Local Notation node:=ThreeRayRim.ThreeRayRim.node.
Local Notation space:=ThreeRaySegments.ThreeRaySegments.space.
Section Marked.
Context {X B Q S V A D:Type}(pos:B->X)(physical:Bool->B)(v:Bool->B)
 (located:forall b,v b=physical b)(raw:X->Join S Q)(read:Q->Join Bool V)
 (change:Join Bool (Join S V)->space Bool A D).
Local Notation turn:=(equiv_trijoin_twist Bool S V).
Let out:=change o turn^-1.
Let cell:=functor_join (idmap:S->S) read.
Let dst:=fun b:Bool=>out(joinr(joinl b)).
Let src:=pos o physical.
Context (polar:maps src (fun b=>@joinr S (Join Bool V) (joinl b)))
 (drawing:maps src dst)(polar_map:polar.1==cell o raw).
Let chart:=MarkedPolarCells.MarkedPolarCells.cell src (idmap:Bool->Bool) change polar.
Context (side:V->A+D)(rim:forall z,include side z=out(joinr z))
 (q:Bool->Q)(vertex:forall b,raw(pos(v b))=joinr(q b))
 (tag:Bool->Bool+V)(code:forall b,read(q b)=see(tag b))
 (at_mark:forall b,tag b=inl b).
Let loc b:=ap pos (located b).
Context (normal:forall b,drawing.1(pos(v b))=include side (see(tag b)))
 (agrees:forall b,(normal b @ ap (include side) (ap see (at_mark b))) @ rim(joinl b)
     =ap drawing.1 (loc b) @ drawing.2 b)
 (gauge:forall b,polar.2 b=polar_map(src b) @
    (ap cell (ap raw (loc b)^ @ vertex b) @ ap joinr (code b @ ap see (at_mark b)))).
Context (h:drawing.1==out o cell o raw)
 (at_vertex:forall b,h(pos(v b)) @ ap (out o cell) (vertex b)=
 ((normal b @ (ap (include side) (code b))^) @ rim(read(q b)))).
Definition compares:compare drawing chart.
Proof.
 exists (fun x=>h x @ (ap out (polar_map x))^). intro b.
 rewrite (MarkedPolarCells.MarkedPolarCells.at_normal src (idmap:Bool->Bool) change polar b), (gauge b),ap_pp.
 refine (concat_pp_p _ _ _ @ whiskerL _ (concat_V_pp _ _) @ _).
 refine (RimNormalMark.RimNormalMark.relocate raw cell out drawing.1 h
  (loc b) (vertex b) (ap joinr (code b @ ap see (at_mark b))) (drawing.2 b) _ (at_vertex b) _).
 refine (whiskerL _ (ap_compose (@joinr S (Join Bool V)) out _)^ @ _).
 exact (RimNormalMark.RimNormalMark.cancel_reading (include side) _ rim
   (normal b) (code b) (ap see (at_mark b)) (rim(joinl b)) 1 @ agrees b).
Defined.
End Marked.
End MarkedGeometricComparison.
