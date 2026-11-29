Require CDNormalizerCarrierColumns CDNormalizerProjectiveSweep.
(** The endpoints of the chosen cone reading use exactly the incidence
    comparison of the common equatorial column. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin.
Require CDNormalizerPoleIncidences CDNormalizerCarrierRead.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCarrierPoleRead.
Import CDNormalizerCarrierRead.CDNormalizerCarrierRead.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Section Pole.
Context `{Funext}(h:functor_join negb negb==idmap).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation L:=(Join@{Set Set Set} Q Unit).
Local Notation Y:=(TriJoin@{Set Set Set Set Set} Bool Bool Bool).
Let core:= (@joinl Q Unit).
Definition shape_at (b:Bool):shape Bool L:=Build_shape
  (fun i=>core(joinl (negb i))) (fun i=>core(joinl i)) (core(joinr (negb b))) (core(joinr b))
  (fun i=>ap core (h(joinl i)))
  (fun i=>CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool (negb i) (joinl (negb b))) (fun i=>CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool i (joinl b)).
Let point (k b:Bool):=CDNormalizerCarrierRead.CDNormalizerCarrierRead.reads h k (joinl b).
Definition normalization (k b:Bool):=ltac:(
 let input:=eval cbv beta zeta delta [point CDNormalizerCarrierRead.CDNormalizerCarrierRead.reads] in (point k b) in
 lazymatch input with (ap _ ?u @ _) @ ap _ ?back =>
 let rt:=eval cbv beta zeta delta [CDNormalizerCarrierRead.CDNormalizerCarrierRead.outer] in u in
 let bt:=eval cbv beta zeta delta [CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.restricts CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.restricts] in back in
 lazymatch bt with (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.S.C.J.restricts _ _ ?witness ?k' (joinl ?b'))^=>
 let apx:=eval cbv beta iota zeta delta [pr2 CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.disk_equator] in ((witness k').2 b') in
 lazymatch apx with (_ @ ap011 _ ?jp ?kq) @ ?w =>
 let ty:=type of w in lazymatch ty with _ = ?last =>
 let jt:=type of jp in lazymatch jt with _ = ?j' =>
 let kt:=type of kq in lazymatch kt with _ = ?kq' =>
 lazymatch rt with @CDNormalizerCarrierRead.CDNormalizerCarrierRead.mapped_back
  ?a ?t ?v ?f ?x0 ?x1 ?y ?z ?l ?p ?q _ _ _ _ ?l' ?p' ?q' ?hl ?jr ?kr ?d ?i0 ?i1 =>
 let s:=constr:(Build_shape x0 x1 y z l p q) in
 exact (@CDNormalizerPoleIncidences.CDNormalizerPoleIncidences.at_vertex a t v s f d i0 i1
  l' p' q' hl H jr kr j' kq' jp kq last w)
 end end end end end end end).
Definition result (k b:Bool):=ltac:(let t:=type of (normalization k b) in lazymatch t with _ = ?out=>exact out end).
Definition at_vertex (k b:Bool):
  point k b=result k b.
Proof. exact (normalization k b). Defined.
End Pole.
End CDNormalizerCarrierPoleRead.

