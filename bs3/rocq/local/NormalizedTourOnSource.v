From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
Require Import UniversalAxis PolygonPolarChart PolygonSemicircles ProjectivePlane PolarAssembly.
Require NormalizedSignedCertificate ReindexedCapSquare.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module NormalizedTourOnSource.
Module S:=NormalizedSignedCertificate.NormalizedSignedCertificate.
Module A:=ReindexedCapSquare.ReindexedCapSquare.
Section Tour.
Context `{Univalence}(Z:BAut@{Set _} Bool)(C X:Set)(a:C->C)(r:X->X)
 (cap:X<~>Join Z C)(comm:cap o r==functor_join (negb_baut_bool Z) a o cap)(arc:Z->forall y,y=a y)
 (tour:merely {y:C & {s:Bool<~>Z & IsEquiv(polygon_tour(polar_labels Z) C a arc y s)}}).
Context (j:Join Bool Z<~>C)(perm:Z<~>Z).
Let v:=j(joinl true).
Context (s:a v=j(joinl false))(halves:forall t,arc t v @ s=ap j (zigzag true false (perm t)))
 (signed:negb_baut_bool Z==perm).
Context (x y:X)(shift:r x=y)(n k:C)(q:a n=k)(hn:n=v)(pn:cap x=joinr n)(ps:cap y=joinr k)
 (sq:ap cap shift @ ps=comm x @ ap (functor_join (negb_baut_bool Z) a) pn @ ap joinr q).
Context (src:Bool->X)(move:r(src true)=src false)(ex:x=src true)(ey:y=src false)
 (same:(ap r ex^ @ shift) @ ey=move).
Let changed:=A.commutes r (negb_baut_bool Z) a cap comm shift pn ps q sq src move ex ey same.
Definition certificate:=S.certificate Z C X a r cap comm arc tour j perm s halves signed src move
 n k q hn (ap cap ex^ @ pn) (ap cap ey^ @ ps) changed.
End Tour.
End NormalizedTourOnSource.
