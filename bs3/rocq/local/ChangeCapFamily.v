From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require Import ChartMonodromy SignedFlags SignedAntipode PolygonPolarChart PolygonSemicircles PolarAssembly.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChangeCapFamily.
Section Polar.
Context `{Univalence}{D:Type}{I:Set}(U:D->I->BAut@{Set _} Bool)(S:D->BAut@{Set _} Bool)(E:D->Set).
Let L(d:D)(i:I):Set:=(U d i).1.
Let X(d:D):Set:=signed_axis_sphere I (L d).
Let Y(d:D):Set:=Join (S d) (E d).
Let F:=forall d:D,X d<~>Y d.
Context (d:D)(q:d=d)(uq:forall i,ap (fun t=>U t i) q=switch_path(U d i))
 (sq:ap S q = switch_path(S d))(h:forall i,merely(L d i<~>Bool)).
Let a:=transport E q.
Let r:X d<~>X d:=signed_axis_antipode I (L d) h.
Let Z:=S d.
Context (arc:Z->forall y,y=a y)
 (tour:merely {y:E d & {s:Bool<~>Z & IsEquiv(polygon_tour (polar_labels Z) (E d) a arc y s)}}).
Let build (f:F):=signed_tour_chart Z (E d) (X d) a r (f d)
 (@polar_projection_commutes _ D I U S E (fun t=>f t) d q uq sq h) arc tour.
Definition same (f g:F)(compare:forall t,f t==g t):build f=build g:=
 ap build (path_forall f g (fun t=>path_equiv (path_forall _ _ (compare t)))).
End Polar.
End ChangeCapFamily.
