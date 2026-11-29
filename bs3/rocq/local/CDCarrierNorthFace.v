(** The signed turn on the north equator, traversed backwards. *)
From HoTT Require Import Basics Types Homotopy.Join.
Require CDCarrierFaceComposition CDNormalizerEdgeFlip CDCarrierSignedInverse.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierNorthFace.
Local Notation edge_turn:=CDNormalizerEdgeFlip.CDNormalizerEdgeFlip.turn.
Local Notation joined:=CDCarrierEdgePasting.CDCarrierEdgePasting.paste.
Local Notation back_face:=CDCarrierFaceComposition.CDCarrierFaceComposition.back_face.

Definition turn (k:Bool):=ltac:(
  let proof:=constr:(edge_turn k false true true) in
  let ty:=type of proof in
  lazymatch ty with (whiskerL _ ?lawR)^ @ ?mid @ whiskerR ?lawL _ = ?chart =>
    lazymatch mid with joined ?f ?g ?h ?l ?r ?l' ?r' ?j ?j' ?a ?b =>
      let tl:=type of lawL in let tr:=type of lawR in
      lazymatch tl with _ = ?u => lazymatch tr with _ = ?v =>
      exact (back_face f g h l r l' r' u v lawL lawR j j' a b chart proof)
      end end end end).
Local Notation align:=CDCarrierFaceInversion.CDCarrierFaceInversion.align.
Local Notation paste_face:=CDCarrierFaceComposition.CDCarrierFaceComposition.paste_face.
Local Notation inverse_face:=CDCarrierSignedInverse.CDCarrierSignedInverse.both.
Section North.
Context `{Funext}(h:functor_join negb negb==idmap)(hh:forall i,h(joinl i)=zigzag (negb i) i i).

Definition north (k:Bool):=ltac:(
 let one:=constr:(inverse_face h hh k true) in
 let two:=constr:(turn k) in
 let t:=type of one in let s:=type of two in
 lazymatch t with align ?f ?g ?p ?l ?m ?l' ?m' ?u ?v ?lawL ?lawM ?j ?k0 ?a ?b = ?c =>
 lazymatch s with align _ _ ?p2 _ ?n _ ?n' _ ?w _ ?lawR ?j2 ?k2 ?a2 ?b2 = ?c2 =>
 exact (paste_face f g p l m l' m' u v lawL lawM j k0 a b c one
   p2 n n' w lawR j2 k2 a2 b2 c2 two) end end).
Local Notation pole_mark:=CDNormalizerPoleChart.CDNormalizerPoleChart.nmark.
Local Notation carries:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.carries_north.
Local Notation Dlocal:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge.
Local Notation Dbeta:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta.
Local Notation plane:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool).
Local Notation plane_beta:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta.
Definition marked (k:Bool):ltac:(
 let ty:=type of (north k) in
 lazymatch ty with align ?f ?g ?p ?l ?r ?l' ?r' ?u ?v ?lawL ?lawR ?j ?k0 _ _ = _ =>
 exact (align f g p l r l' r' u v lawL lawR j k0
   (pole_mark h hh f (fun i b=>Dlocal Bool i (joinl b)) (fun i b=>(Dbeta Bool i b)^))
   (carries h hh k) =
   pole_mark h hh plane (fun i b=>@jglue Bool (Join@{Set Set Set} Bool Bool) i (joinl b))
       (plane_beta Bool Bool)) end)
 :=north k.
End North.
End CDCarrierNorthFace.
