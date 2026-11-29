From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Spheres.
From HoTT.WildCat Require Import Core Universe Equiv.
Require Import ProjectivePlane UniversalAxis PolygonSemicircles PolygonMarkedChart.
Require SignedFoldEndpoints.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SignedNormalizationAtRay.
Definition path_reading {A B C:Type}(f:A->B)(g:B->C){x y z:A}{a:B}{s:C}
 (p:s=g a)(m:a=f x)(q:x=y)(r:y=z):
 (((p @ 1) @ ap g m) @ ap g (ap f q)) @ ap g (ap f r) = p @ ap g (m @ ap f (q @ r)).
Proof. destruct q,r. cbn [ap concat]. rewrite ?concat_p1. reflexivity. Defined.
Section Polygon.
Universe i.
Context `{Univalence}(T:two_point_sets@{i Set Set Set})(C:Set)(m:merely(Sphere@{Set} 1=C:>Set))
 (a:C->C)(arc:T.1->forall z,z=a z)
 (tour:merely {y:C & {s:Bool<~>T.1 & IsEquiv(polygon_tour T C a arc y s)}})
 (j:Join Bool T.1<~>C)(perm:T.1<~>T.1).
Let v:=j(joinl true).
Context (south:a v=j(joinl false))(halves:forall t,arc t v @ south=ap j (zigzag true false (perm t))).
Let norm:=signed_join_normalization T C m a arc tour j perm south halves.
Local Ltac read_norm y act:=let t:=eval cbv beta zeta delta [norm signed_join_normalization signed_normalization] in (norm (joinr y)) in
 lazymatch t with ((?p @ ?q) @ ?r) @ ?s=>act p q r s end.
Definition endpoint (y:C):=ltac:(read_norm y ltac:(fun p q r s=>
 lazymatch r with functor2_join _ ?coord _ =>
 lazymatch s with functor2_join _ ?inv _ =>
 lazymatch inv with fun z=>ap ?rr (?fold z) =>
 let ty:=type of (fold y) in lazymatch ty with ?g = ?k =>
 exact (fun (z:Susp T.1) (t:k=z)=>
   (path_reading rr (@joinr T.1 _) p (coord y) (fold y) t :
    norm (joinr y) @ ap joinr (ap rr t) = p @ ap joinr (coord y @ ap rr (fold y @ t))))
 end end end end)).
Local Ltac replace_fold h witness:=let t:=type of h in lazymatch t with _ = ?p @ ap ?ray (?coord @ ap ?radius _) =>
 exact (h @ ap (fun k=>p @ ap ray (coord @ ap radius k)) witness) end.
Definition north:=ltac:(
 let witness:=constr:(SignedFoldEndpoints.SignedFoldEndpoints.north_end T C m a arc tour j perm south halves) in
 let ty:=type of witness in lazymatch ty with _ @ ?eta = _=>
 let h:=constr:(endpoint v North eta) in replace_fold h witness end).
Definition south_ray:=ltac:(
 let witness:=constr:(SignedFoldEndpoints.SignedFoldEndpoints.south_end T C m a arc tour j perm south halves) in
 let ty:=type of witness in lazymatch ty with (?inv @ ?p) @ ?eta = _=>
 let h:=constr:(endpoint (a v) South (p @ eta)) in
 let adjusted:=constr:(concat_p_pp inv p eta @ witness) in replace_fold h adjusted end).
End Polygon.
End SignedNormalizationAtRay.
