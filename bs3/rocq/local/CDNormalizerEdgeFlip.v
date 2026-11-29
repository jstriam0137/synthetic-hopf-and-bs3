Require CDNormalizerCarrierColumns CDNormalizerProjectiveSweep.
(** The equatorial reversal for either ordering of the two signs. *)
From HoTT Require Import Basics Types Homotopy.Join.
Require CDNormalizerFlipPasting CDNormalizerCarrierMarkings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerEdgeFlip.
Section Cone.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Let c:=(@joinl Q Unit).
Let f:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.read_map Bool Bool.
Definition turn (k i j b:Bool):=CDNormalizerFlipPasting.CDNormalizerFlipPasting.turn c (f k) _ _
 ((CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool i b)^) ((CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool j b)^)
 (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.rim Bool Bool k i (joinl b)) (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.rim Bool Bool k j (joinl b))
 (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.boundary Bool Bool k i b) (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.boundary Bool Bool k j b)
 (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.undo (ap (f k)) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool i b) (ap_compose c (f k) (jglue i b)) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool i b))
 (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.undo (ap (f k)) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool j b) (ap_compose c (f k) (jglue j b)) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool j b)).
End Cone.
End CDNormalizerEdgeFlip.
