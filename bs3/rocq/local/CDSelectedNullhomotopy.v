(** A specified nullhomotopy of the original Cayley--Dickson Hopf
    attaching composite into the quaternionic delooping. *)
From HoTT Require Import Basics Types Pointed Spaces.Spheres.
From HoTT.Axioms Require Import Univalence.
Require CDSelectedAttaching CDSelectedCaps.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module CDSelectedNullhomotopy.
Local Notation BS3:=SyntheticS3Delooping.SyntheticS3Delooping.BS3.
Local Notation trivialization:=SyntheticS3Delooping.SyntheticS3Delooping.loop_BS3.
Local Opaque CDNormalizerSelectedProfile.CDNormalizerSelectedProfile.matching_caps.
Definition attaching_nullhomotopy (z:psphere@{Set} 7):
  point BS3=CayleyDicksonAttachment.cd_attaching_composite trivialization^-1* z:=
  CDSelectedAttaching.CDSelectedAttaching.from_matching_caps CDSelectedCaps.CDSelectedCaps.matching z.
Definition multiplication_agrees:=
  fst (CayleyDicksonAttachment.cd_attaching_criterion trivialization^-1*) attaching_nullhomotopy.
End CDSelectedNullhomotopy.

Check CDSelectedNullhomotopy.attaching_nullhomotopy.
Check CDSelectedNullhomotopy.multiplication_agrees.
Print Assumptions CDSelectedNullhomotopy.attaching_nullhomotopy.
