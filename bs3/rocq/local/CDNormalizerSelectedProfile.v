(** Glue the two concrete signed hemisphere readings at the public Boolean sweep. *)
From HoTT Require Import Basics Types Pointed Homotopy.Join Spaces.Spheres.
From HoTT.Axioms Require Import Univalence.
Require CDNormalizerPhysicalCalibration CDNormalizerCarrierImage CDNormalizerCarrierGluing.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerSelectedProfile.
Local Notation input:=CDNormalizerPhysicalCalibration.CDNormalizerPhysicalCalibration.literal_input.
Local Notation raw:=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.raw.
Local Notation panel:=CDNormalizerCarrierImage.CDNormalizerCarrierImage.panel.
Local Notation image:=CDNormalizerCarrierImage.CDNormalizerCarrierImage.image.
Local Notation compare:=CDNormalizerCarrierGluing.CDNormalizerCarrierGluing.compare.
Local Notation at_longitude:=CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.at_longitude.
Local Notation longitude:=CDEulerHopfInput.CDEulerHopfInput.longitude.
Local Notation identifies:=CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.selected.
Local Notation native:=CDNormalizerPhysicalCalibration.CDNormalizerPhysicalCalibration.native.
Local Notation marked:=CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked.
Local Notation actual:=CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude.
Local Definition glued:=compare (raw input.1 input.2) (panel input.1 input.2) (image input.1 input.2).
Definition matching_caps:=ltac:(let t:=type of glued in
  lazymatch t with forall (_:?n)(_ : ?s),_=>exact (n*s)%type end).
Definition profile_from_caps (p:matching_caps):marked=actual.
Proof.
  refine (glued (fst p) (snd p) @ _). apply path_forall. intro s.
  pose (j:=CDEulerUniformSquare.CDEulerUniformSquare.input_read (Sphere@{Set} 0) Bool equiv_S0_Bool s).
  exact (ap (fun d=>at_longitude d s (longitude s) j) (path_forall _ _ native)^ @
    identifies s (longitude s) j).
Defined.
End CDNormalizerSelectedProfile.
