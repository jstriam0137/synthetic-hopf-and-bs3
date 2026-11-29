(** The edge marking used by the uniform reversal is exactly the
    equatorial marking in the angular chart. *)
From HoTT Require Import Basics Types Homotopy.Join.
Require CDNormalizerEdgeFlip CDCarrierAxisComposition.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerFlipAxis.
Local Notation flip:=CDNormalizerEdgeFlip.CDNormalizerEdgeFlip.turn.
Local Notation signed:=CDCarrierAxisComposition.CDCarrierAxisComposition.signed_axis.
Local Opaque CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.rim
  CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.boundary
  CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.undo
  CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta.
Section Equator.
Universe large. Constraint Set < large.
Definition to_signed (k i j b:Bool):ltac:(
 let ty:=type of (flip@{large large} k j i b) in
 lazymatch ty with _ @ whiskerR ?left _ = _ =>
   exact (left=signed@{large large large large Set Set} k i j b) end).
Proof. reflexivity. Defined.
End Equator.
End CDNormalizerFlipAxis.
