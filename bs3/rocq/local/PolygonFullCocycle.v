From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Spheres.
Require Import UniversalAxis PolygonPolarChart PolygonSemicircles ProjectivePlane PolarAssembly.
Require CocycleAlongChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PolygonFullCocycle.
Section Polygon.
Universe i.
Context `{Univalence}(T:two_point_sets@{i Set Set Set})(C X:Set)(a:C->C)(r:X->X)
 (cap:X<~>Join T.1 C)(comm:cap o r==functor_join (polar_swap T) a o cap)
 (circle:merely(Sphere@{Set} 1=C:>Set))(arc:T.1->forall y,y=a y)
 (tour:merely {y:C & {s:Bool<~>T.1 & IsEquiv (polygon_tour T C a arc y s)}}).
Let signed:=polar_chart_of_polygon T C X a r cap comm circle arc tour.
Local Ltac unpack z k:=let raw:=eval cbv beta zeta iota delta [signed polar_chart_of_polygon pr2] in (signed.2.2 z) in k raw.
Context (x y:X)(move:r x=y)(n s:C)(pn:cap x=joinr n)(ps:cap y=joinr s)(q:a n=s)
 (sq:ap cap move @ ps=comm x @ ap (functor_join (polar_swap T) a) pn @ ap joinr q).
Local Opaque polar_swap polygon_polar_equator polygon_polar_antipode polygon_polar_class polar_halfturn.
Definition computation:=ltac:(
 unpack x ltac:(fun chart=>
 lazymatch chart with @ap _ _ ?g _ _ (comm x) @ (?f @ (?mid @ ?last)) =>
 lazymatch f with (functor_join_compose ?sigma ?aa _ ?e _)^ =>
 lazymatch last with functor_join_compose _ _ _ ?half _ =>
 lazymatch mid with functor2_join _ (fun z=>(?step z)^) _ =>
 let t:=constr:(CocycleAlongChart.CocycleAlongChart.at_node sigma a e half step r cap comm x y move n s pn ps q sq) in
 let ty:=type of t in lazymatch ty with ?L = (?k @ ?w) @ ?u =>
 let j:=constr:(ap (concat (ap g (comm x))) (concat_pp_p f mid last)) in
 let adjust:=constr:(j : k = signed.2.2 x) in
 exact (t @ whiskerR (whiskerR adjust w) u) end end end end end)).
End Polygon.
End PolygonFullCocycle.
