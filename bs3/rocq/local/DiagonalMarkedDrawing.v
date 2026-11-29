From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells AxisCharts DiagonalCharts.
Require DiagonalDrawingInstances PhysicalFlagDrawing PolarChamberDrawings MarkedFlagChart MixedAngularCharts DiagonalCellGaugeInstances DiagonalTagInstance.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalMarkedDrawing.
Local Notation geo:=DiagonalCellGaugeInstances.DiagonalCellGaugeInstances.cap.
Local Notation cell:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.cell.
Local Notation R:=PolarChamberDrawings.PolarChamberDrawings.diagonal.
Local Notation normal_color:=FlagNormalGraphBeta.FlagNormalGraphBeta.normal_color.
Local Notation proves:=MarkedFlagChart.MarkedFlagChart.proves.
Local Notation drawing_map:=DiagonalDrawingInstances.DiagonalDrawingInstances.drawing.
Local Notation normal_mark:=DiagonalDrawingInstances.DiagonalDrawingInstances.normal.
Local Notation colour:=DiagonalDrawingInstances.DiagonalDrawingInstances.colour.
Section Flag.
Polymorphic Universe a.
Polymorphic Constraint Set<a.
Local Opaque SignedExplicitDisks.SignedExplicitDisks.chart CapEquator.CapEquator.equator_equiv ColoredCaps.ColoredCaps.sorted_eq
  PhysicalFlagDrawing.PhysicalFlagDrawing.incident.

Context `{Univalence}.
Let cap_family:=@geo@{a} H.
Local Ltac domain g:=let t:=type of g in lazymatch t with forall _:?X,_=>exact X end.
Context (T:ltac:(domain cap_family))(i:ltac:(domain (cap_family T)))(d:ltac:(domain (cap_family T i))).
Local Notation A:=(RotationTorsors.RotationTorsors.signs T i).
Local Notation D:=(DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation e:=(DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i).
Local Ltac assemble:=
 let physical:=constr:(@geo@{a} H T i d) in
 let args:=eval cbv beta iota zeta delta [geo DiagonalGeometricCell.DiagonalGeometricCell.geometric] in physical in
 let drawing:=eval cbv beta iota zeta delta [drawing_map PhysicalFlagDrawing.PhysicalFlagDrawing.map] in
  (@drawing_map@{a} H T i d) in
 lazymatch args with @cell ?hu ?I ?S ?V ?hs ?L ?hv ?lab ?edge ?face ?j ?v ?phys ?located ?ang=>
 lazymatch drawing with ?start ?ha ?hd ?c ?adj ?n ?a ?p ?bound=>
 let side:=constr:(@inl A D) in
 let change:=constr:(functor_join (idmap:Bool->Bool) (join_sym D A)) in
 let rim:=constr:(@MixedMeridianComparison.MixedMeridianComparison.diagonal_rim hu Bool A D) in
 let fixed:=constr:(fst (@MixedMeridianComparison.MixedMeridianComparison.diagonal_nodes hu Bool A D)) in
 let center:=constr:(fun t=>@joinr Bool (Join A D) (@joinr A D (p t))) in
 let radius:=constr:(@R _ _ _ _ L ha hd c adj n a p bound) in
 let beta:=constr:(fun b=>@colour@{a} H T i d b true) in
 let normal:=constr:(@normal_mark@{a} H T i d) in
 let hit:=constr:(@DiagonalTagInstance.DiagonalTagInstance.hit@{a} H T i d hv) in
 let ty:=type of hit in let code:=lazymatch ty with forall x,_=ThreeRayRim.ThreeRayRim.label _ (?g x).1=>g end in
 let f:=constr:(@proves hu I S V A D hs ha ha hd L hv lab edge face j v phys located ang side change rim
   c adj center radius beta (fun _=>1) fixed normal (fun b=>concat_p1 _) code hit) in
 refine (fun h nodes=>f h nodes _)
 end end.
Local Ltac from_gauge term:=
 let ty:=type of term in lazymatch ty with _ = _ @ ap _ (_ @ ap _ ?p)=>
   exists p;exact term end.
Definition comparison:=ltac:(assemble; intros []; [let z:=constr:(@DiagonalCellGaugeInstances.DiagonalCellGaugeInstances.north@{a} H T i d) in from_gauge z | let z:=constr:(@DiagonalCellGaugeInstances.DiagonalCellGaugeInstances.south@{a} H T i d) in from_gauge z]).
End Flag.
End DiagonalMarkedDrawing.
