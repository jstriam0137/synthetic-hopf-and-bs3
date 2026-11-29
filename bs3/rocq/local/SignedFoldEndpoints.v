From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Spheres.
From HoTT.WildCat Require Import Core Universe Equiv.
Require Import ProjectivePlane UniversalAxis PolygonSemicircles PolygonMarkedChart.
Require InverseFoldAtPole.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SignedFoldEndpoints.
Section Labeled.
Universe i.
Context `{Univalence}(T:two_point_sets@{i Set Set Set})(C:Set)(m:merely(Sphere@{Set} 1=C:>Set))
 (a:C->C)(arc:T.1->forall z,z=a z)
 (tour:merely {y:C & {s:Bool<~>T.1 & IsEquiv(polygon_tour T C a arc y s)}})
 (j:Join Bool T.1<~>C)(perm:T.1<~>T.1).
Let v:=j(joinl true).
Context (south:a v=j(joinl false))(halves:forall t,arc t v @ south=ap j (zigzag true false (perm t))).
Local Ltac extract_fold y k :=
 let t:=eval cbv beta zeta delta [PolygonMarkedChart.inverse_fold] in
 (PolygonMarkedChart.inverse_fold T C m a arc tour j perm south halves y) in
 lazymatch t with @ap _ _ _ ?f ?g ?path =>
 lazymatch path with context [@path_forall _ _ _ _ _ ?h] => k f g h end end.
Let g:=ltac:(extract_fold v ltac:(fun f g h=>exact g)).
Definition at_pole (s:Susp T.1):=ltac:(
 extract_fold v ltac:(fun f g h=>exact (InverseFoldAtPole.InverseFoldAtPole.at_point f g h s))).
Definition north_end:
 PolygonMarkedChart.inverse_fold T C m a arc tour j perm south halves v @ eissect g North =
 PolygonSemicircles.polygon_north T C m a arc tour v.
Proof.
 pose proof (at_pole North) as k.
 change ((PolygonMarkedChart.inverse_fold T C m a arc tour j perm south halves v @ 1) @ eissect g North =
  PolygonSemicircles.polygon_north T C m a arc tour v) in k.
 rewrite concat_p1 in k. exact k.
Defined.
Definition south_end:
 (PolygonMarkedChart.inverse_fold T C m a arc tour j perm south halves (a v) @ ap g^-1 south) @ eissect g South =
 PolygonSemicircles.polygon_south T C m a arc tour v := at_pole South.
End Labeled.
End SignedFoldEndpoints.
