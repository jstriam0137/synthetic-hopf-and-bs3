(** Compatibility of the selected via markings on the signed equator,
    including the one-step and two-step chart readings. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin.
Require CDCarrierAxisComposition CDCarrierEdgePasting CDNormalizerPoleChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierMarkedVia.
Module A:=CDCarrierAxisComposition.CDCarrierAxisComposition.
Module F:=CDCarrierEdgePasting.CDCarrierEdgePasting.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Section Via.
Context {S T V:Type}(c:S->T)(f:T->V){x y z:S}(l:x=y)(p:x=z)(q:y=z)(ij:l=p@q^)
  {p0:c x=c z}{q0:c y=c z}(a:p0=ap c p)(b:q0=ap c q)
  {p1:f(c x)=f(c z)}{q1:f(c y)=f(c z)}(d:ap (f o c) p=p1)(e:ap (f o c) q=q1).
Let d0:ap f p0=p1:=(ap (ap f) a @ (ap_compose c f p)^) @ d.
Let e0:ap f q0=q1:=(ap (ap f) b @ (ap_compose c f q)^) @ e.
Context (m:ap f (p0@q0^)=p1@q1^)(em:m=pair f d0 e0).
Local Notation pathpair:=CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path.
Let localVia:=(ap (ap c) ij @ pathpair c p q) @ ap011 (fun u v=>u@v^) a^ b^.
Let targetVia:=(ap (ap (f o c)) ij @ pathpair (f o c) p q) @ ap011 (fun u v=>u@v^) d e.

Let lm:ap (ap c) ij @ pair c a^ b^ = 1 @ localVia:=concat_p_pp _ _ _ @ (concat_1p _)^.
Let um:ap (ap (f o c)) ij @ pair (f o c) d e = 1 @ targetVia:=concat_p_pp _ _ _ @ (concat_1p _)^.
Let side:=whiskerL (ap (ap f) localVia) em @ CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.compose_label c f l p q ij a b d e.
Definition assemble:=
 (whiskerL (ap (ap (f o c)) ij) (A.axis c f p q a b d e m em))^ @ 
 F.paste c f ij 1 (pair c a^ b^) (ap_compose c f l)^ m localVia targetVia lm side @
 whiskerR (F.fixed (ap_compose c f l)) targetVia.
Definition face:assemble=um.
Proof.
 unfold assemble,side,lm,um,localVia,targetVia in *. clear lm um side localVia targetVia.
 unfold d0,e0 in *. clear d0 e0.
 revert m em. refine (paths_ind_r _ _ _).
 revert p0 a. refine (paths_ind_r _ _ _). revert q0 b. refine (paths_ind_r _ _ _).
 destruct d,e. revert l ij. refine (paths_ind_r _ _ _). destruct p,q. reflexivity.
Defined.
End Via.
Section Signed.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Let core:=(@joinl Q Unit).
Local Notation plane:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool).
Let localedge (i b:Bool):=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool i (joinl b).
Let le (i b:Bool):ap core (jglue i b)=localedge i b:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool i b)^.
Let sphereedge (i b:Bool):=@jglue Bool Q i (joinl b).
Let se (i b:Bool):ap plane (jglue i b)=sphereedge i b:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool i b.
Let emb (k:Bool):=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.read_map Bool Bool k.

Context `{Funext}(h:functor_join negb negb==idmap)(hh:forall i,h(joinl i)=zigzag (negb i) i i).
Local Notation Pvia:=CDNormalizerPoleChart.CDNormalizerPoleChart.via_mark.
Local Notation sphereVia:=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.via.
Local Notation diskVia:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.via.
Local Notation actual:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.carries_via.
Local Notation mark:=CDNormalizerCarrierRead.CDNormalizerCarrierRead.mark.
Local Notation ml:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.left_mark.
Local Notation aq:=CDNormalizerPoleChart.CDNormalizerPoleChart.axis.
Definition signed (k i:Bool):=ltac:(
 let native:=constr:(actual h hh k i) in
 let term:=eval cbv beta zeta delta [actual] in native in
 lazymatch term with whiskerL _ ?em @
   @CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.compose_label ?S ?T ?V ?c ?f ?x ?y ?z ?l ?p ?q ?ij
     ?p0 ?q0 ?a ?b ?p1 ?q1 ?d ?e =>
  let et:=type of em in lazymatch et with ?m = _ =>
   exact (@face S T V c f x y z l p q ij p0 q0 a b p1 q1 d e m em)
  end end).
End Signed.
End CDCarrierMarkedVia.
