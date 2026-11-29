(** The signed chart comparisons close both cap cubes of the physical hemisphere. *)
From HoTT Require Import Basics Types Homotopy.Join Spaces.Spheres.
Require CDCarrierCalibratedCaps CDCarrierFourFaces.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierCapCubes.
Section Caps.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
 (hh:forall i,h(joinl i)=zigzag (negb i) i i)(k:Sphere@{Set} 0).
Definition north:=CDCarrierCalibratedCaps.CDCarrierCalibratedCaps.north h hh k
  (CDCarrierFourFaces.CDCarrierFourFaces.north h hh k).
Definition south:=CDCarrierCalibratedCaps.CDCarrierCalibratedCaps.south h hh k
  (CDCarrierFourFaces.CDCarrierFourFaces.south h hh k).
End Caps.
End CDCarrierCapCubes.
