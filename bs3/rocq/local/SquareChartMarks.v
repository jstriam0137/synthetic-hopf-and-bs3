From HoTT Require Import Basics Types HSet.
From HoTT.Universes Require Import BAut.
Require SquareUniverseInstances ExplicitSquareTour ExplicitSquareRays SquareExplicitNormals SquareCommonSource.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareChartMarks.
Section Flag.
Polymorphic Universe reading_level.
Polymorphic Constraint Set < reading_level.
Context `{Univalence}.
Let chart_family:=@SquareUniverseInstances.SquareUniverseInstances.chart@{reading_level} H.
Local Ltac domain f:=let t:=type of f in lazymatch t with forall _:?P,_=>exact P end.
Context (T:ltac:(domain chart_family)).
Context (i:ltac:(domain (chart_family T))).
Context (d:ltac:(domain (chart_family T i))).
Let chart:=chart_family T i d.
Let physical:=@SquareUniverseInstances.SquareUniverseInstances.physical@{reading_level} H T i d.
Let far:=@SquareUniverseInstances.SquareUniverseInstances.far@{reading_level} H T i d.
Let near:=@SquareUniverseInstances.SquareUniverseInstances.near@{reading_level} H T i d.
Let hv:=@PolarCharts.PolarCharts.vertex_set _ _ (AxisCharts.RotatingChart.are_axes T) (RotationTorsors.RotationTorsors.signs T)
 (fun k=>trunc_el_baut(SquareSemicircles.SquareSemicircles.labels T k)).
Local Opaque FlagNormalChart.FlagNormalChart.axis_flag_equator RotationTorsors.RotationTorsors.axes
 RotationTorsors.RotationTorsors.signs EquatorPolygon.square_nodes
 SignedExplicitDisks.SignedExplicitDisks.chart CapEquator.CapEquator.equator_equiv
 SquareTriangleSectors.SquareTriangleSectors.normal_vertex ColoredCaps.ColoredCaps.flag_point
 SquareFlagNormalization.SquareFlagNormalization.bridge SquareCommonSource.SquareCommonSource.encoding.
Local Notation zp:=(FlagNormalChart.FlagNormalChart.nodes T i d (inr(inl true))).
Let northern:=ltac:(
 lazymatch type of near with _ = ?ray ?loc ?angle=>
 let pos:=constr:(SquareCommonSource.SquareCommonSource.encoding T i zp) in
 let q:=constr:(ap (fun t=>ray t angle) (@path_ishprop _ (@istrunc_paths _ _ hv _ _) loc pos)) in
 exact (near @ q) end).
Let north_at_chart : chart true = physical true := northern.
Let south_at_chart : chart false = physical false := far.
Definition both : forall b:Bool,chart b=physical b :=
 Bool_ind (fun b=>chart b=physical b) north_at_chart south_at_chart.
End Flag.
End SquareChartMarks.
