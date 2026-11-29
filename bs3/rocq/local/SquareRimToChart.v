From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require SquareDrawingLevels SquareRimLevels SortedMeridianWitness.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareRimToChart.
Local Notation pres:=SortedPhysicalComparison.SortedPhysicalComparison.boundary_condition.
Local Notation physical:=SquarePhysicalChart.SquarePhysicalChart.on_vertices.
Local Notation rim:=SquareRimMeridians.SquareRimMeridians.h.
Local Notation meridian:=SquareRimMeridians.SquareRimMeridians.m.
Local Notation vertex:=SquareRimMeridians.SquareRimMeridians.node.

Section Flag.
Polymorphic Universe u. Polymorphic Constraint Set < u.
Context `{Univalence}.
Let family:=@SquareDrawingLevels.SquareDrawingLevels.physical@{u} H.
Local Ltac domain f:=let ty:=type of f in lazymatch ty with forall _:?P,_=>exact P end.
Context (T:ltac:(domain family)).
Context (i:ltac:(domain (family T))).
Context (d:ltac:(domain (family T i))).
Local Opaque SortedPhysicalRadii.SortedPhysicalRadii.graph SortedGraphRadii.SortedGraphRadii.radial
 CapEquator.CapEquator.equator_equiv SignedExplicitDisks.SignedExplicitDisks.chart
 PhysicalFlagDrawing.PhysicalFlagDrawing.incident ColoredCaps.ColoredCaps.sorted_eq.
Local Opaque MixedAngularCharts.MixedAngularCharts.chart FlagNormalChart.FlagNormalChart.axis_flag_equator.
Local Strategy expand [SortedPhysicalRadii.SortedPhysicalRadii.radial equiv_functor_join
 BAut.BAut_pr1 SquareSemicircles.SquareSemicircles.labels ColoredCaps.ColoredCaps.equator
 SortedChartCriterion.SortedChartCriterion.meridians].
Local Opaque SortedRimGeometry.SortedRimGeometry.rim RotationTorsors.RotationTorsors.signs
 RotationTorsors.RotationTorsors.axes DiagonalCharts.RotatingDiagonal.orientation_at_vertex
 AxisCharts.RotatingChart.axes_decidable.
Local Strategy expand [ChartMonodromy.two_signs].
Definition on_vertices:=ltac:(
 let api:=constr:(@SquareDrawingLevels.SquareDrawingLevels.physical@{u} H T i d) in
 let ty:=type of api in lazymatch ty with forall _:?premise,_=>
 lazymatch premise with @pres _ _ _ _ _ _ _ _ _ _ ?hv _ _ _ _ _ _ _ _ _ _=>
 refine (fun law:premise=>_);let law:=match goal with k:premise|-_=>k end in
 let h:=constr:(@SquareRimLevels.SquareRimLevels.angular@{u} H T i d hv) in
 let m:=constr:(@SquareRimLevels.SquareRimLevels.radial@{u} H T i d hv) in
 idtac "Checking the equator homotopy";
 let receiver:=constr:(api law h) in let receiver_type:=type of receiver in let native:=type of m in
 lazymatch receiver_type with forall _:(@SortedChartCriterion.SortedChartCriterion.meridians ?I ?S ?N ?A ?D ?L
   ?hs ?ha ?hd ?lab ?ed ?fc ?col ?adj ?pole ?ok ?post ?fixed ?given),_=>
 lazymatch native with context[@SortedGraphRadii.SortedGraphRadii.radial _ _ _ _ _ _ ?ha' ?hd']=>
 idtac "Reconciling the set witnesses";
 let adapt:=constr:(@SortedMeridianWitness.SortedMeridianWitness.reconcile H I S N A D L hs ha hd lab ed fc col adj
   pole ok post fixed given ha' hd') in
 let across:=constr:(receiver (adapt (fun s x=>concat_p1 _ @ m s x))) in
 let nodes:=constr:(@SquareRimLevels.SquareRimLevels.node@{u} H T i d hv) in
 idtac "Composing the vertex formulas";
 exact (fun x=>(across x @ nodes x) @ whiskerR (whiskerR (concat_1p _) _) _)
 end end end end).
End Flag.
End SquareRimToChart.
