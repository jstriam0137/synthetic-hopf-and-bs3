(** The two closed-cone calculations give a single marked longitude
    for the specified projective sweep. *)
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Suspension Spaces.Spheres.
From HoTT.Axioms Require Import Univalence.
Require CDNormalizerSelectedProfile CDCarrierCapCubes.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDSelectedCaps.
Local Notation input:=CDNormalizerPhysicalCalibration.CDNormalizerPhysicalCalibration.literal_input.
Local Notation axis:=CDCarrierAxisComposition.CDCarrierAxisComposition.signed_axis.
Local Notation north_cube:=CDCarrierCapCubes.CDCarrierCapCubes.north.
Local Notation south_cube:=CDCarrierCapCubes.CDCarrierCapCubes.south.
Local Notation cap_north:=CDNormalizerConeCapCriterion.CDNormalizerConeCapCriterion.north.
Local Notation cap_south:=CDNormalizerConeCapCriterion.CDNormalizerConeCapCriterion.south.
Local Notation caps:=CDNormalizerSelectedProfile.CDNormalizerSelectedProfile.matching_caps.
Section Glue.
Universe j. Constraint Set < j.
Let op:=input@{Set Set Set Set Set j j Set Set Set Set Set j Set Set Set Set Set Set Set Set Set Set Set Set}.
Let a (k:Sphere@{Set} 0):=axis@{j j j j Set Set} (S0_to_Bool k) true false true.
Let b (k:Sphere@{Set} 0):=axis@{j j j j Set Set} (S0_to_Bool k) true false false.
Let north (k:Sphere@{Set} 0):=
  cap_north@{j j} op.1 op.2 k (a k) (b k) (north_cube op.1 op.2 k).
Let south (k:Sphere@{Set} 0):=
  cap_south@{j j} op.1 op.2 k (a k) (b k) (south_cube op.1 op.2 k).
Definition matching:caps@{j Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set j Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set j Set j Set}:=
  (fun k=>north k @ (north North)^,fun k=>south k @ (south North)^).
End Glue.
End CDSelectedCaps.
