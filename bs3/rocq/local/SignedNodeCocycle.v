From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
Require Import UniversalAxis PolygonPolarChart PolygonSemicircles ProjectivePlane PolarAssembly.
Require PolygonFullCocycle.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SignedNodeCocycle.
Definition change_poles {V C:Type}{s t:V->V}(h:s==t)(a:C->C)
 {z:Join V C}{c:C}(p:z=joinr c):
 ap (functor_join s a) p = functor2_join h (fun y=>idpath (a y)) z @ ap (functor_join t a) p.
Proof.
 pose (u:=functor2_join h (fun y=>idpath(a y))). pose proof (concat_Ap u p) as q.
change (ap (functor_join s a) p @ 1=u z @ ap (functor_join t a) p) in q. exact ((concat_p1 _)^ @ q).
Defined.
Section Tour.
Universe i.
Context `{Univalence}(Z:BAut@{Set _} Bool)(C X:Set)(a:C->C)(r:X->X)
 (cap:X<~>Join Z C)(comm:cap o r==functor_join (negb_baut_bool Z) a o cap)(arc:Z->forall y,y=a y)
 (tour:merely {y:C & {s:Bool<~>Z & IsEquiv(polygon_tour(polar_labels Z) C a arc y s)}}).
Let signed:=signed_tour_chart Z C X a r cap comm arc tour.
Local Ltac read_chart k:=let v:=eval cbv beta zeta delta [signed signed_tour_chart] in signed in
 lazymatch v with @polar_chart_of_polygon ?u ?T ?D ?V ?a ?r ?cap ?comm ?circle ?arc ?tour =>
 k u T D V a r cap comm circle arc tour end.
Let e:=ltac:(read_chart ltac:(fun u T D V a r cap comm circle arc tour=>
 exact (@polygon_polar_equator u T D circle a arc tour))).
Let step:=ltac:(read_chart ltac:(fun u T D V a r cap comm circle arc tour=>
 exact (@polygon_polar_antipode u T D circle a arc tour))).
Let comm':=ltac:(read_chart ltac:(fun u T D V a r cap comm circle arc tour=>exact comm)).
Context (x y:X)(move:r x=y)(n s:C)(pn:cap x=joinr n)(ps:cap y=joinr s)(q:a n=s)
 (sq:ap cap move @ ps=comm x @ ap (functor_join (negb_baut_bool Z) a) pn @ ap joinr q).
Local Opaque polar_swap polar_label_swap polygon_polar_class polygon_polar_equator polygon_polar_antipode.
Let sq': ap cap move @ ps=comm' x @ ap (functor_join (polar_swap (polar_labels Z)) a) pn @ ap joinr q.
Proof.
 refine (sq @ _). unfold comm'.
 rewrite (change_poles (fun t=>(polar_label_swap Z t)^) a pn).
 rewrite !concat_pp_p. reflexivity.
Defined.
Let skeleton:=ltac:(read_chart ltac:(fun u T D V a r cap comm circle arc tour=>
 exact (@PolygonFullCocycle.PolygonFullCocycle.computation u T D V a r cap comm circle arc tour))).
Definition computation:=skeleton x y move n s pn ps q sq'.
End Tour.
End SignedNodeCocycle.
