(** The physical pole comparison, reduced to its two individual
    equatorial zigzag markings. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.
Require CDNormalizerCarrierPoleRead CDNormalizerIncidenceMarks CDNormalizerCarrierMarkings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCarrierPoleMarks.
Local Notation scalar:=CDNormalizerIncidenceMarks.CDNormalizerIncidenceMarks.from_pointwise.
Local Notation details:=CDNormalizerPoleIncidences.CDNormalizerPoleIncidences.at_vertex.
Local Notation at_vertex:=CDNormalizerCarrierPoleRead.CDNormalizerCarrierPoleRead.at_vertex.
Local Notation normalization:=CDNormalizerCarrierPoleRead.CDNormalizerCarrierPoleRead.normalization.
Local Notation actual:=CDNormalizerCarrierRead.CDNormalizerCarrierRead.reads.
Local Notation polar:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.equator_mark.
Section Angular.
Context `{Funext}(h:functor_join negb negb==idmap).
Definition seam (k b:Bool):=ltac:(
  let n:=eval cbv beta zeta delta [normalization] in (normalization h k b) in
  lazymatch n with @details ?a ?t ?v ?s ?f ?d ?u ?u' ?l ?p ?q ?hl ?FE ?jr ?kr ?j' ?k' ?jp ?kq _ _ =>
    lazymatch jp with path_forall ?j0 _ ?x=>lazymatch kq with path_forall ?k0 _ ?y=>
    exact (@scalar FE a t v s f d u u' l p q hl j0 j' k0 k' x y) end end end).
Definition summary (k b:Bool):=ltac:(
  let u:=type of (seam k b) in
  let p:=type of (normalization h k b) in
  lazymatch u with _ = ap011 ?edges _ _=>lazymatch p with _ = (_ @ ?tail) =>
    exact ((ap011 edges (polar k true false b) (polar k false true (negb b))) @ tail) end end).
Definition at_pole (k b:Bool):actual h k (joinl b)=summary k b.
Proof.
  refine (at_vertex h k b @ _).
  unfold CDNormalizerCarrierPoleRead.CDNormalizerCarrierPoleRead.result.
  lazymatch goal with |- (_ @ ?tail) = _=>exact (whiskerR (seam k b) tail) end.
Defined.
End Angular.
End CDNormalizerCarrierPoleMarks.
