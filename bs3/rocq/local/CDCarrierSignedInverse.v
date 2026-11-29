(** Invert the actual calibrated chart face at both equatorial poles. *)
From HoTT Require Import Basics Types Homotopy.Join.
Require CDCarrierFaceInversion CDCarrierMarkedVia.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierSignedInverse.
Local Notation V:=CDCarrierMarkedVia.CDCarrierMarkedVia.signed.
Local Notation joined:=CDCarrierEdgePasting.CDCarrierEdgePasting.paste.
Local Notation inverse_face:=CDCarrierFaceInversion.CDCarrierFaceInversion.inverse_face.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Section Generic.
Context {S T V:Type}(c:S->T)(f:T->V){x y z:S}(l:x=y)(p:x=z)(q:y=z)(ij:l=p@q^)
  {p0:c x=c z}{q0:c y=c z}(a:p0=ap c p)(b:q0=ap c q)
  {p1:f(c x)=f(c z)}{q1:f(c y)=f(c z)}(d:ap (f o c) p=p1)(e:ap (f o c) q=q1).
Let d0:ap f p0=p1:=(ap (ap f) a @ (ap_compose c f p)^) @ d.
Let e0:ap f q0=q1:=(ap (ap f) b @ (ap_compose c f q)^) @ e.
Context (m:ap f (p0@q0^)=p1@q1^)(em:m=pair f d0 e0).
Definition generic:=ltac:(
 let w:=constr:(CDCarrierMarkedVia.CDCarrierMarkedVia.face c f l p q ij a b d e m em) in let t0:=type of w in let t:=eval cbv beta iota zeta delta [CDCarrierMarkedVia.CDCarrierMarkedVia.assemble] in t0 in
 lazymatch t with (whiskerL _ ?er)^ @ joined ?c ?f ?ij ?l ?r ?l' ?r' ?j' ?j'' ?a ?b @ whiskerR ?el _ = ?v =>
 let tl:=type of el in let tr:=type of er in
 lazymatch tl with _ = ?ml=>lazymatch tr with _ = ?mr=>
 exact (inverse_face c f ij l r l' r' ml mr el er j' j'' a b v w) end end end).
End Generic.
Section Signed.
Context `{Funext}(h:functor_join negb negb==idmap)(hh:forall i,h(joinl i)=zigzag (negb i) i i).
Definition both (k i:Bool):=ltac:(
 let native:=constr:(CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.carries_via h hh k i) in
 let term:=eval cbv beta zeta delta [CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.carries_via] in native in
 lazymatch term with whiskerL _ ?em @
   @CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.compose_label ?S ?T ?V ?c ?f ?x ?y ?z ?l ?p ?q ?ij
     ?p0 ?q0 ?a ?b ?p1 ?q1 ?d ?e =>
  let et:=type of em in lazymatch et with ?m = _ =>
   exact (@generic S T V c f x y z l p q ij p0 q0 a b p1 q1 d e m em)
  end end).
Definition south (k:Bool):=both k false.
End Signed.
End CDCarrierSignedInverse.
