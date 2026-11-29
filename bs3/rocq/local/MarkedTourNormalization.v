From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
Require Import UniversalAxis PolygonPolarChart PolygonSemicircles ProjectivePlane PolarAssembly.
Require FlagAngleTransport PolygonMarkedMap.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedTourNormalization.
Module A:=FlagAngleTransport.FlagAngleTransport.
Module M:=PolygonMarkedMap.PolygonMarkedMap.
Section Tour.
Context `{Univalence}(Z:BAut@{Set _} Bool)(C X:Set)(a:C->C)(r:X->X)
 (cap:X<~>Join Z C)(comm:cap o r==functor_join (negb_baut_bool Z) a o cap)(arc:Z->forall y,y=a y)
 (tour:merely {y:C & {s:Bool<~>Z & IsEquiv(polygon_tour(polar_labels Z) C a arc y s)}}).
Let T:=polar_labels Z.
Let chart:=signed_tour_chart Z C X a r cap comm arc tour.
Context (j:Join Bool Z<~>C)(perm:Z<~>Z).
Let v:=j(joinl true).
Context (s:a v=j(joinl false))(halves:forall t,arc t v @ s=ap j (zigzag true false (perm t)))
 (signed:negb_baut_bool Z==perm)(src:Bool->X)
 (beta:forall bit,cap(src bit)=joinr(if bit then v else a v)).
Local Ltac unpack k:=let c:=eval cbv beta zeta delta [chart signed_tour_chart] in chart in
 lazymatch c with @polar_chart_of_polygon ?u ?T ?C ?X ?a ?r ?cap ?cm ?circle ?arc ?tour =>
 k T circle a arc tour end.
Let rename:=ltac:(let t:=eval cbv beta zeta delta [A.radius_for_swap] in (A.radius_for_swap Z perm signed) in
 lazymatch t with ap _ ?p=>exact p end).
Definition normalized:=ltac:(unpack ltac:(fun T circle a arc tour=>
 exact (M.normalized T C circle a arc tour j perm s halves (polar_swap T) rename cap src beta))).
Definition normalized_rays:=ltac:(unpack ltac:(fun T circle a arc tour=>
 exact (M.normalized_rays T C circle a arc tour j perm s halves (polar_swap T) rename cap src beta))).
End Tour.
End MarkedTourNormalization.
