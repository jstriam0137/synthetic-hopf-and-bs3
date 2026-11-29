From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells AxisCharts DiagonalCharts.
Require SquareGeometricCell PhysicalFlagDrawing PolarChamberDrawings MarkedFlagChart MixedAngularCharts SquareCellGauge SquareFlagVertices.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareMarkedDrawing.
Local Notation geo:=SquareGeometricCell.SquareGeometricCell.geometric.
Local Notation cell:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.cell.
Local Notation R:=PolarChamberDrawings.PolarChamberDrawings.axial.
Local Notation normal_color:=FlagNormalGraphBeta.FlagNormalGraphBeta.normal_color.
Local Notation proves:=MarkedFlagChart.MarkedFlagChart.proves.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Notation A:=(RotationTorsors.RotationTorsors.signs T i).
Local Notation D:=(DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation e:=(DiagonalCharts.RotatingDiagonal.orientation_at_vertex T d i).
Local Ltac assemble:=
 let physical:=constr:(geo T i d) in
 let args:=eval cbv beta iota zeta delta [geo] in physical in
 let drawing:=eval cbv beta iota zeta delta [PhysicalFlagDrawing.PhysicalFlagDrawing.map] in
  (PhysicalFlagDrawing.PhysicalFlagDrawing.map T i d) in
 lazymatch args with @cell ?hu ?I ?S ?V ?hs ?L ?hv ?lab ?edge ?face ?j ?v ?phys ?located ?ang=>
 lazymatch drawing with ?start ?ha ?hd ?c ?adj ?n ?a ?p ?bound=>
 let side:=constr:(fun x:A=>@inr A D (e x)) in
 let change:=constr:(functor_join (idmap:Bool->Bool) (functor_join (idmap:A->A) e)) in
 let rim:=constr:(@MixedAngularCharts.MixedAngularCharts.axial_rim hu Bool A A D e) in
 let fixed:=constr:(fst (@MixedAngularCharts.MixedAngularCharts.axial_nodes hu Bool A A D e)) in
 let center:=constr:(fun t=>@joinr Bool (Join A D) (@joinl A D (a t))) in
 let radius:=constr:(@R _ _ _ _ L ha hd c adj n a p bound) in
 let beta:=constr:(fun b=>normal_color T i d b true) in
 let normal:=constr:(PhysicalFlagDrawing.PhysicalFlagDrawing.normal T i d) in
 let code:=constr:(SquareSharedCode.SquareSharedCode.labels T i d hv) in
 let hit:=constr:(fun x=>(SquareFlagVertices.SquareFlagVertices.actual T i d hv x)^) in
 let f:=constr:(@proves hu I S V A D hs ha ha hd L hv lab edge face j v phys located ang side change rim
   c adj center radius beta (fun _=>1) fixed normal (fun b=>concat_p1 _) code hit) in
 refine (fun h nodes=>f h nodes _)
 end end.
Local Ltac from_gauge term:=
 let ty:=type of term in lazymatch ty with _ = _ @ ap _ (_ @ ap _ ?p)=>
   exists p;exact term end.
Definition comparison:=ltac:(assemble; intro b; let z:=constr:(SquareCellGauge.SquareCellGauge.computes T i d b) in from_gauge z).
End Flag.
End SquareMarkedDrawing.
