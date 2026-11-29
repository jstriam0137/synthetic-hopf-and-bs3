(** The south pole through the two charts with its original markings. *)
From HoTT Require Import Basics Types Homotopy.Join.
Require CDCarrierSignedInverse.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierSouthFace.
Section Signed.
Context `{Funext}(h:functor_join negb negb==idmap)(hh:forall i,h(joinl i)=zigzag (negb i) i i).
Let south:=CDCarrierSignedInverse.CDCarrierSignedInverse.south h hh.
Local Notation align:=CDCarrierFaceInversion.CDCarrierFaceInversion.align.
Local Notation pole:=CDNormalizerPoleChart.CDNormalizerPoleChart.smark.
Local Notation carries:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.carries_south.
Local Notation localedge:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge.
Local Notation localbeta:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta.
Local Notation plane:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool).
Local Notation planebeta:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta.
Definition marked (k:Bool):ltac:(
 let ty:=type of (south k) in lazymatch ty with align ?f ?g ?p ?l ?r ?l' ?r' ?u ?v ?lc ?rc ?j ?j'' _ _ = _ =>
 exact (align f g p l r l' r' u v lc rc j j''
  (pole h hh f (fun i b=>localedge Bool i (joinl b)) (fun i b=>(localbeta Bool i b)^))
  (carries h hh k) = pole h hh plane (fun i b=>@jglue Bool (Join@{Set Set Set} Bool Bool) i (joinl b)) (planebeta Bool Bool)) end)
  :=south k.
End Signed.
End CDCarrierSouthFace.
