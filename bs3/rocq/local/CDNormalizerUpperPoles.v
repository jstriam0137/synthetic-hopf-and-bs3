(** Calibrate the upper square at both poles of the physical hemisphere. *)
From HoTT Require Import Basics Types Homotopy.Join Spaces.Spheres.
Require CDNormalizerConeCapCriterion CDNormalizerOrientedAdjustments CDCarrierAxisComposition.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerUpperPoles.
Local Notation circle:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.circle.
Local Notation nchange:=CDNormalizerConeCapCriterion.CDNormalizerConeCapCriterion.north_change.
Local Notation schange:=CDNormalizerConeCapCriterion.CDNormalizerConeCapCriterion.south_change.
Local Notation vr:=CDNormalizerOrientedAdjustments.CDNormalizerOrientedAdjustments.vertical_reading.
Local Notation hr:=CDNormalizerOrientedAdjustments.CDNormalizerOrientedAdjustments.horizontal_reading.
Local Notation signed:=CDCarrierAxisComposition.CDCarrierAxisComposition.signed_axis.
Local Notation compose:=CDRelativeSquareMap.CDRelativeSquareMap.compose.
Section Poles.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
 (hh:forall i,h(joinl i)=zigzag (negb i) i i)(k:Sphere@{Set} 0).
Let a:=signed@{j j j j Set Set} (S0_to_Bool k) true false true.
Let b:=signed@{j j j j Set Set} (S0_to_Bool k) true false false.
Local Ltac upper sign :=
 let t0:=lazymatch sign with true=>constr:(nchange@{j} k a b (circle@{j j} h hh true)) | false=>constr:(schange@{j} k a b (circle@{j j} h hh false)) end in
 let t:=eval cbv beta zeta delta [nchange schange] in t0 in
 lazymatch t with compose ?f ?g ?m ?n ?m1 ?n1 ?p ?q ?p1 ?q1 ?z @ _ =>
 let pf:=lazymatch sign with true=>constr:(vr@{Set Set Set} f g _ _ m n p q a b z)
   | false=>constr:(hr@{Set Set Set} f g _ _ m n p q a b z) end in
 let ty:=type of pf in lazymatch ty with @paths ?s _ ?rhs=>exact (pf:@paths s t0 rhs) end end.
Definition north:=ltac:(upper true).
Definition south:=ltac:(upper false).
End Poles.
End CDNormalizerUpperPoles.
