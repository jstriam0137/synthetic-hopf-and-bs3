(** The equatorial four-edge calibration suffices for each physical cap cube. *)
From HoTT Require Import Basics Types Homotopy.Join Spaces.Spheres.
Require CDCarrierCapReduction CDCarrierCapInterchange CDCarrierCalibrationData.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierCalibratedCaps.
Local Notation north_data:=CDCarrierCalibrationData.CDCarrierCalibrationData.north.
Local Notation south_data:=CDCarrierCalibrationData.CDCarrierCalibrationData.south.
Local Notation cn:=CDCarrierCapInterchange.CDCarrierCapInterchange.north.
Local Notation cs:=CDCarrierCapInterchange.CDCarrierCapInterchange.south.
Local Notation N:=CDCarrierCapReduction.CDCarrierCapReduction.north.
Local Notation S:=CDCarrierCapReduction.CDCarrierCapReduction.south.
Local Opaque CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.sequential
 CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.slide
 CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.read
 CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.rebase.
Section Cone.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
  (hh:forall i,h(joinl i)=zigzag (negb i) i i)(k:Sphere@{Set} 0).
Local Definition north_trace (p:north_data@{j Set j Set Set Set Set Set Set j Set Set Set Set Set Set} h hh k):CDCarrierCapReduction.CDCarrierCapReduction.north_marks@{j} h hh k.
Proof. let picked:=constr:(cn@{j Set j Set Set Set Set Set Set} h hh k p) in exact picked. Defined.
Definition north (p:north_data@{j Set j Set Set Set Set Set Set j Set Set Set Set Set Set} h hh k):=N@{j} h hh k (north_trace p).
Local Definition south_trace (p:south_data@{j Set j Set Set Set Set Set Set j Set Set Set Set Set Set} h hh k):CDCarrierCapReduction.CDCarrierCapReduction.south_marks@{j} h hh k.
Proof. let picked:=constr:(cs@{j Set j Set Set Set Set Set Set} h hh k p) in exact picked. Defined.
Definition south (p:south_data@{j Set j Set Set Set Set Set Set j Set Set Set Set Set Set} h hh k):=S@{j} h hh k (south_trace p).
End Cone.
End CDCarrierCalibratedCaps.
