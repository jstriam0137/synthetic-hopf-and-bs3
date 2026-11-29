From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import SignedFlags FlagCells AxisCharts DiagonalCharts.
Require DiagonalDrawingInstances DiagonalCellGaugeInstances DiagonalGeometricCell PhysicalFlagDrawing PolarChamberDrawings PhysicalChartAgreement CenterFromCorner SortedChamberLabels MixedAngularCharts OctahedralCellCharts.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalPhysicalAligned.
Local Notation cap:=DiagonalCellGaugeInstances.DiagonalCellGaugeInstances.cap.
Local Notation drawing:=DiagonalDrawingInstances.DiagonalDrawingInstances.drawing.
Local Notation cell:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.cell.
Local Notation sa:=RotationTorsors.RotationTorsors.signs.
Local Notation dp:=DiagonalCharts.RotatingDiagonal.poles.
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_axes.
Local Existing Instance DiagonalCharts.RotatingDiagonal.finite_poles.
Section Flag.
Polymorphic Universe carrier.
Polymorphic Constraint Set<carrier.
Context `{Univalence}.
Let family:=@cap@{carrier} H.
Local Ltac domain f:=let t:=type of f in lazymatch t with forall _:?a,_=>exact a end.
Context (T:ltac:(domain family))(i:ltac:(domain (family T)))(d:ltac:(domain (family T i))).
Local Notation inh:=(DiagonalCharts.RotatingDiagonal.axes_inhabited T).
Local Notation other:=(DiagonalCharts.RotatingDiagonal.others_exist T).
Local Notation side:=(DiagonalCharts.RotatingDiagonal.side_at T d).
Local Notation bit:=(SquareTriangleSectors.SquareTriangleSectors.normal_bit T i d).
Local Notation A:=(sa T i).
Local Notation D:=(dp T d).
Local Notation R:=PolarChamberDrawings.PolarChamberDrawings.diagonal.
Local Notation one:=(OctahedralCellCharts.OctahedralCellCharts.rank_graph T).
Local Ltac data f:=
 let capdata:=eval cbv beta iota zeta delta [cap DiagonalGeometricCell.DiagonalGeometricCell.geometric] in (@cap@{carrier} H T i d) in
 let drawing:=eval cbv beta iota zeta delta [drawing PhysicalFlagDrawing.PhysicalFlagDrawing.map] in
      (@drawing@{carrier} H T i d) in
 lazymatch capdata with @cell ?hu ?I ?S ?U ?hs ?L ?hv ?lab ?edge ?face ?j ?v ?phys ?located ?ang=>
 lazymatch drawing with ?start ?ha ?hd ?color ?adj ?n ?a ?p ?bounded=>
 let pole:=constr:(@inr A D) in
 let center:=constr:(fun s:S=>@joinr Bool (Join A D) (@joinr A D s)) in
 let radius:=constr:(@R _ _ _ _ L ha hd color adj n a p bounded) in
 let ok:=constr:(@SortedChamberLabels.SortedChamberLabels.diagonal _ I D
  (DiagonalCharts.RotatingDiagonal.finite_axes T) (DiagonalCharts.RotatingDiagonal.finite_poles T d)
  i inh other L side bit) in
 let dest:=constr:(center o p) in
 let faces:=constr:(@CenterFromCorner.CenterFromCorner.first_center hu I S hs L hv lab edge face p (fun _=>1) _ center) in
 let read:=constr:(j^-1 o (@CapEquator.CapEquator.equator_equiv hu S I L hs hv lab edge)) in
 let change:=constr:(functor_join (idmap:Bool->Bool) (join_sym D A)) in
 let post:=constr:(MixedAngularCharts.MixedAngularCharts.chart read change) in
 let start:=constr:(f hu I S Bool A D L hs ha hd hv one lab edge face color adj pole ok dest radius faces) in
 exact (fun proof=>start proof post (fun _=>1))
 end end.
(* The vertex theorem also exposes the homotopy on the entire flag complex. *)
Definition on_vertices:=ltac:(data constr:(@PhysicalChartAgreement.PhysicalChartAgreement.at_vertex)).
End Flag.
End DiagonalPhysicalAligned.
