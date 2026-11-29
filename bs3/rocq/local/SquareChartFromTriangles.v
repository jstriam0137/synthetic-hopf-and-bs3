From HoTT Require Import Basics Types.
Require SquareRimToChart SquareDrawingLevels.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareChartFromTriangles.
Local Notation raw:=SquareRimToChart.SquareRimToChart.on_vertices.
Local Notation marked:=SquareMarkedDrawing.SquareMarkedDrawing.comparison.
Local Strategy expand [MixedAngularCharts.MixedAngularCharts.chart].
Local Opaque SignedExplicitDisks.SignedExplicitDisks.chart PhysicalFlagDrawing.PhysicalFlagDrawing.incident
  FlagNormalChart.FlagNormalChart.axis_flag_equator CapEquator.CapEquator.equator_equiv.
Section Flag.
Polymorphic Universe u. Polymorphic Constraint Set < u.
Context `{Univalence}.
Let family:=@SquareDrawingLevels.SquareDrawingLevels.marked@{u} H.
Local Ltac domain f:=let ty:=type of f in lazymatch ty with forall _:?P,_=>exact P end.
Context (T:ltac:(domain family))(i:ltac:(domain (family T)))(d:ltac:(domain (family T i))).
Definition comparison:=ltac:(
 let node:=constr:(@raw@{u} H T i d) in let ty:=type of node in
 lazymatch ty with forall tr:?premise,_=>
 refine (fun proof:premise=>_);let proof:=match goal with k:premise|-_=>k end in
 let evidence:=constr:(node proof) in let result:=type of evidence in
 lazymatch result with forall x,?g _ @ _ = _=>exact (family T i d g evidence) end end).
End Flag.
End SquareChartFromTriangles.
