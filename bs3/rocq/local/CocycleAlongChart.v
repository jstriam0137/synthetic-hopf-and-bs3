From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require PolygonCocycleAtNode.
Local Open Scope path_scope.
Module CocycleAlongChart.
Module N:=PolygonCocycleAtNode.PolygonCocycleAtNode.
Section Charts.
Context {V C D X:Type}(sigma:V->V)(a:C->C)(e:C->D)(b:D->D)(cross:forall c,b(e c)=e(a c))
 (r:X->X)(cap:X->Join V C)(comm:cap o r==functor_join sigma a o cap).
Let g:=functor_join (idmap:V->V) e.
Definition coherence (x:X):=
 ap g (comm x) @ N.natural sigma a e b cross (cap x).
Context (x y:X)(move:r x=y)(n s:C)(pn:cap x=joinr n)(ps:cap y=joinr s)(q:a n=s)
 (sq:ap cap move @ ps=comm x @ ap (functor_join sigma a) pn @ ap joinr q).
Definition at_node:ap (g o cap) move @ ap g ps =
 coherence x @ ap (functor_join sigma b) (ap g pn) @ ap joinr (cross n @ ap e q):=
 ap (fun k=>k @ ap g ps) (ap_compose cap g move) @
 @N.diagram V C D sigma a e b cross (cap x) (cap (r x)) (cap y) n s (ap cap move) (comm x) pn ps q sq.
End Charts.
End CocycleAlongChart.
