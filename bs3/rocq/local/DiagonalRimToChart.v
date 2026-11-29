From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require DiagonalAlignedVertexLevel CoherentHexagonRimLevels SortedMeridianWitness.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module DiagonalRimToChart.
Local Notation pres:=SortedPhysicalComparison.SortedPhysicalComparison.boundary_condition.

Local Definition at_node {Y:Type}{a b c d:Y}{u v:a=d}
 (p:a=b)(q:b=c)(r:c=d)(top:u=v)(bottom:v=((1@p)@q)@r)
 : u=(p@q)@r := (top@bottom) @ whiskerR (whiskerR (concat_1p p) q) r.
Section Flag.
Polymorphic Universe u. Polymorphic Constraint Set < u.
Context `{Univalence}.
Let family:=@DiagonalAlignedVertexLevel.DiagonalAlignedVertexLevel.physical@{u} H.
Local Ltac domain f:=let ty:=type of f in lazymatch ty with forall _:?P,_=>exact P end.
Context (T:ltac:(domain family)).
Context (i:ltac:(domain (family T))).
Context (d:ltac:(domain (family T i))).
Local Opaque SortedPhysicalRadii.SortedPhysicalRadii.graph SortedGraphRadii.SortedGraphRadii.radial
 CapEquator.CapEquator.equator_equiv SignedExplicitDisks.SignedExplicitDisks.chart
 PhysicalFlagDrawing.PhysicalFlagDrawing.incident ColoredCaps.ColoredCaps.sorted_eq.
Local Opaque MixedAngularCharts.MixedAngularCharts.chart HexagonFlagNormalization.HexagonFlagNormalization.diagonal_flag_equator.
Local Strategy expand [SortedPhysicalRadii.SortedPhysicalRadii.radial equiv_functor_join
 BAut.BAut_pr1 HexagonMonodromy.HexagonMonodromy.L HexagonMonodromy.HexagonMonodromy.P ColoredCaps.ColoredCaps.equator
 SortedChartCriterion.SortedChartCriterion.meridians].
Local Opaque SortedRimGeometry.SortedRimGeometry.rim RotationTorsors.RotationTorsors.signs
 RotationTorsors.RotationTorsors.axes.
Local Strategy expand [ChartMonodromy.two_signs].
Local Opaque MeridianFromCodes.MeridianFromCodes.comparison
 MixedMeridianComparison.MixedMeridianComparison.diagonal_rim.
Local Strategy expand [CoherentHexagonRimLevels.CoherentHexagonRimLevels.rim
 CoherentHexagonRim.CoherentHexagonRim.h SignedAngularMeridians.SignedAngularMeridians.diagonal_h
 SortedAngularMeridians.SortedAngularMeridians.diagonal_h].
Definition on_vertices:=ltac:(
 let api:=constr:(@DiagonalAlignedVertexLevel.DiagonalAlignedVertexLevel.physical@{u} H T i d) in
 let ty:=type of api in lazymatch ty with forall _:?premise,_=>
 lazymatch premise with @pres _ _ _ _ _ _ _ ?hS _ _ ?hv _ _ _ _ _ _ _ _ _ _=>
 refine (fun law:premise=>_);let law:=match goal with k:premise|-_=>k end in
 let h:=constr:(@CoherentHexagonRimLevels.CoherentHexagonRimLevels.rim@{u} H T i d hv) in
 let m:=constr:(@CoherentHexagonRimLevels.CoherentHexagonRimLevels.meridian@{u} H T i d hv) in
 idtac "Checking the equator homotopy";
 let receiver:=constr:(api law h) in let receiver_type:=type of receiver in let native:=type of m in
 lazymatch receiver_type with forall _:(@SortedChartCriterion.SortedChartCriterion.meridians ?I ?S ?N ?A ?D ?L
   ?hs ?ha ?hd ?lab ?ed ?fc ?col ?adj ?pole ?ok ?post ?fixed ?given),_=>
 lazymatch native with context[@SortedGraphRadii.SortedGraphRadii.radial _ _ _ _ _ _ ?ha' ?hd']=>
 idtac "Reconciling the set witnesses";
 let adapt:=constr:(@SortedMeridianWitness.SortedMeridianWitness.reconcile H I S N A D L hs ha hd lab ed fc col adj
   pole ok post fixed given ha' hd') in
 let across:=constr:(receiver (adapt (fun s x=>concat_p1 _ @ m s x))) in
 let nodes:=constr:(@CoherentHexagonRimLevels.CoherentHexagonRimLevels.vertex@{u} H T i d hv) in
 idtac "Composing the vertex formulas";
 let tv:=type of nodes in lazymatch tv with forall _:?X,_=>
 refine (fun x:X=>_);let x:=match goal with u:X|-_=>u end in
 let bottom:=constr:(nodes x) in let top:=constr:(across x) in let t:=type of bottom in
 lazymatch t with _=((_@?p)@?q)@?r=>
 exact (at_node p q r top bottom) end end
 end end end end).
End Flag.
End DiagonalRimToChart.
