From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
Require Import UniversalAxis PolygonPolarChart PolygonSemicircles ProjectivePlane PolarAssembly.
Require SignedNodeCocycle SignedVertexMarks.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedSignedChartLaw.
Module A:=SignedNodeCocycle.SignedNodeCocycle.
Module M:=SignedVertexMarks.SignedVertexMarks.
Section Tour.
Universe i.
Context `{Univalence}(Z:BAut@{Set _} Bool)(C X:Set)(a:C->C)(r:X->X)
 (cap:X<~>Join Z C)(comm:cap o r==functor_join (negb_baut_bool Z) a o cap)(arc:Z->forall y,y=a y)
 (tour:merely {y:C & {s:Bool<~>Z & IsEquiv(polygon_tour(polar_labels Z) C a arc y s)}}).
Let chart:=signed_tour_chart Z C X a r cap comm arc tour.
Context (x y:X)(move:r x=y)(n k v:C)(q:a n=k)(hn:n=v)
 (pn:cap x=joinr n)(ps:cap y=joinr k)
 (sq:ap cap move @ ps=comm x @ ap (functor_join (negb_baut_bool Z) a) pn @ ap joinr q).
Let node:=A.computation Z C X a r cap comm arc tour x y move n k pn ps q sq.
Local Opaque polar_halfturn polar_swap polygon_polar_equator polygon_polar_antipode.
Definition marked:=ltac:(let t:=type of node in
 lazymatch t with _ = (?coh ?x @ ap (functor_join ?sigma ?half) _) @ ap joinr (?step ?n @ ap ?e ?q) =>
 exact (M.at_mark r sigma a half e step cap coh x y move n k v q hn pn ps node)
 | _ = (?coh ?x @ ap ?anti _) @ ap joinr (?step ?n @ ap ?e ?q) =>
 let op:=eval cbv beta iota zeta delta [polar_antipode] in anti in
 lazymatch op with functor_join ?sigma ?half=>
 exact (M.at_mark r sigma a half e step cap coh x y move n k v q hn pn ps node) end end).
End Tour.
End MarkedSignedChartLaw.
