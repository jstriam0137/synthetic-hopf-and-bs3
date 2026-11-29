From HoTT Require Import Basics Types.
Require DiagonalRimToChart DiagonalMarkedDrawing.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalChartFromTriangles.
Local Notation raw:=DiagonalRimToChart.DiagonalRimToChart.on_vertices.
Local Polymorphic Definition marked@{a | Set < a} := @DiagonalMarkedDrawing.DiagonalMarkedDrawing.comparison@{
a a Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set a Set Set Set Set Set Set Set Set
}.
Local Strategy expand [MixedAngularCharts.MixedAngularCharts.chart].
Local Opaque SignedExplicitDisks.SignedExplicitDisks.chart PhysicalFlagDrawing.PhysicalFlagDrawing.incident
  HexagonFlagNormalization.HexagonFlagNormalization.diagonal_flag_equator CapEquator.CapEquator.equator_equiv.
Section Flag.
Polymorphic Universe a.
Polymorphic Constraint Set<a.
Context `{Univalence}.
Let marked_family:=@marked@{a} H.
Local Ltac domain f:=let t:=type of f in lazymatch t with forall _:?T,_=>exact T end.
Context (T:ltac:(domain marked_family))(i:ltac:(domain (marked_family T)))(d:ltac:(domain (marked_family T i))).
Definition comparison:=ltac:(
 let node:=constr:(@raw@{a} H T i d) in let ty:=type of node in
 lazymatch ty with forall tr:?premise,_=>
 refine (fun proof:premise=>_);let proof:=match goal with k:premise|-_=>k end in
 let evidence:=constr:(node proof) in let result:=type of evidence in
 lazymatch result with forall x,?g _ @ _ = _=>exact (marked_family T i d g evidence) end end).
End Flag.
End DiagonalChartFromTriangles.
