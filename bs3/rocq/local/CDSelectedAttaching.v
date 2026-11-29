(** The two signed cone readings determine a homotopy of the original
    Cayley--Dickson attaching composite into the specified delooping. *)
From HoTT Require Import Basics Types Pointed Homotopy.Join Spaces.Spheres.
From HoTT.Axioms Require Import Univalence.
From Octonionic Require Import JoinRec2Naturality.
Require CDNormalizerSelectedProfile
  CDActualSignedFrame CDEulerAttachment CDWeightedComparison CayleyDicksonAttachment.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module CDSelectedAttaching.
Local Notation marked:=CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked.
Local Notation actual:=CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude.
Local Notation matching_caps:=CDNormalizerSelectedProfile.CDNormalizerSelectedProfile.matching_caps.
Local Notation profile_from_caps:=CDNormalizerSelectedProfile.CDNormalizerSelectedProfile.profile_from_caps.
Local Notation cd:=CDLongitudeDiagram.CDLongitudeDiagram.cayley_dickson.
Local Notation euler:=CDWeightedComparison.CDWeightedComparison.euler_diagram.
Local Notation data:=CDLongitudeDiagram.CDLongitudeDiagram.data.
Local Notation BS3:=SyntheticS3Delooping.SyntheticS3Delooping.BS3.
Local Notation trivialization:=SyntheticS3Delooping.SyntheticS3Delooping.loop_BS3.
Local Definition diagrams (h:marked=actual):cd=euler.
Proof.
  apply CDLongitudeDiagram.CDLongitudeDiagram.equal. intros a b c d.
  exact (CDWeightedComparison.CDWeightedComparison.cd_frame a b c d @
    CDWeightedComparison.CDWeightedComparison.change_filler h a b c d @
    (CDWeightedComparison.CDWeightedComparison.euler_frame a b c d)^).
Defined.
Definition from_matching_caps (p:matching_caps)(z:psphere@{Set} 7):
  point BS3=CayleyDicksonAttachment.cd_attaching_composite trivialization^-1* z:=
  CDEulerAttachment.CDEulerAttachment.attaching_null
    (CDActualSignedFrame.CDActualSignedFrame.chosen_agreement
       (fun a x=>ap (fun d=>evaluate_join2 (data d) a x) (diagrams (profile_from_caps p))^ @
          CDLongitudeDiagram.CDLongitudeDiagram.computes a x)) z.
End CDSelectedAttaching.
