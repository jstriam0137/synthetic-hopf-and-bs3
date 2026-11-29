From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Spheres.
From HoTT.WildCat Require Import Core Universe Equiv.
Require Import ProjectivePlane UniversalAxis PolygonSemicircles PolygonMarkedChart.
Require SignedNormalizationAtRay SwappedRayGauge FlagAngleTransport.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SharedRadiusAtPoles.
Module S:=SignedNormalizationAtRay.SignedNormalizationAtRay.
Module G:=SwappedRayGauge.SwappedRayGauge.
Module A:=FlagAngleTransport.FlagAngleTransport.
Section Polygon.
Universe i.
Context `{Univalence}(T:two_point_sets@{i Set Set Set})(C:Set)(m:merely(Sphere@{Set} 1=C:>Set))
 (a:C->C)(arc:T.1->forall z,z=a z)
 (tour:merely {y:C & {s:Bool<~>T.1 & IsEquiv(polygon_tour T C a arc y s)}})
 (j:Join Bool T.1<~>C)(perm:T.1<~>T.1).
Let v:=j(joinl true).
Context (s:a v=j(joinl false))(halves:forall t,arc t v @ s=ap j (zigzag true false (perm t))).
Let norm:=signed_join_normalization T C m a arc tour j perm s halves.
Context (tau:T.1<~>T.1)(rename:perm=tau).
Let other:=A.angle T tau.
Let finish (z:Join T.1 C):=
 ap (fun h:Join Bool T.1<~>polar_circle (A.based T)=>functor_join (idmap:T.1->T.1) (h o j^-1) z)
  (ap (A.angle T) rename) @ functor_join_compose (idmap:T.1->T.1) j^-1 idmap other z.
Definition marked (z:Join T.1 C):=norm z @ finish z.
Local Opaque PolygonSemicircles.polygon_chart polygon_polar_equator polygon_polar_class polar_halfturn
 polar_radius PolygonMarkedChart.inverse_fold AngleAtPoles.AngleAtPoles.endpoint.
Local Ltac complete_at y bit p basecase reading:=
 let e:=constr:(G.change T C j perm tau rename y bit p) in
 let t:=type of e in let m:=type of reading in
 lazymatch t with ?fin @ ?tag = _ => lazymatch m with ?first @ _ = _ =>
 let link:=constr:(e @ basecase) in idtac "matched ray";
 let v:=constr:(ap (concat first) link) in
 let endp:=constr:(v @ reading) in idtac "matched fold";
 exact (concat_pp_p first fin tag @ endp) end end.
Definition north:=ltac:(
 let s0:=constr:(G.north T C j perm) in let reading:=constr:(S.north T C m a arc tour j perm s halves) in
 complete_at v true (eissect j (joinl true)) s0 reading).
Definition south:=ltac:(
 let s0:=constr:(G.south T C j perm (a v) s) in let reading:=constr:(S.south_ray T C m a arc tour j perm s halves) in
 complete_at (a v) false (ap j^-1 s @ eissect j (joinl false)) s0 reading).
End Polygon.
End SharedRadiusAtPoles.
