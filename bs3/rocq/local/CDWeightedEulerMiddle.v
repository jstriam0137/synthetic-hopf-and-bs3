Require CDEulerCoordinates CDEulerUniformSpecialization CDNormalizerProjectedDiamond CDProjectiveRotations.
(** Identify the center of the signed Euler edge in the phase coordinates
    of the public weighted diagram, including the double conjugation. *)
From HoTT Require Import Basics Types Pointed Cubical.PathSquare Homotopy.Join
  Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDNormalizerCentralRectangle CDWeightedComparison CDEulerHopfInput.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDWeightedEulerMiddle.
Local Notation C:=(Sphere@{Set} 1).
Local Notation m:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Local Notation O:=two_point_origin@{Set Set Set _}.
Section Phases.
Context `{Univalence}.
Definition phase (a b c d:C):
  CDEulerCoordinates.CDEulerCoordinates.read (CDProjectiveRotations.CDProjectiveRotations.rotate O (m a (bar (bar b))) (CDEulerHopfInput.CDEulerHopfInput.longitude (CDEulerHopfInput.CDEulerHopfInput.ratio c d)))=CDWeightedComparison.CDWeightedComparison.phase a b c d.
Proof.
  refine (CDEulerCoordinates.CDEulerCoordinates.rotation_coordinate _ _ @ ap (m _) (CDEulerHopfInput.CDEulerHopfInput.longitude_read _) @ _).
  exact (ap (fun u=>m (bar (m a u)) (CDEulerHopfInput.CDEulerHopfInput.ratio c d)) (CDProjectiveRotations.CDProjectiveRotations.bar_involution b)).
Defined.
Definition center (a b c d:C):=ltac:(
  let h:=constr:(phase a b c d) in
  let v:=constr:(CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.marked_rectangle (m a (bar b)) (m a (bar (bar b)))
    (CDEulerHopfInput.CDEulerHopfInput.longitude (CDEulerHopfInput.CDEulerHopfInput.ratio c d)) (CDWeightedComparison.CDWeightedComparison.phase a b c d) h) in
  exact (exist CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.square_at ((CDWeightedComparison.CDWeightedComparison.weighted CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude a b c d).1) v)).
Definition agrees (a b c d:C):
  center a b c d=CDWeightedComparison.CDWeightedComparison.weighted CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude a b c d.
Proof.
  apply (path_sigma' _ 1).
  exact (CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.computes (m a (bar b)) (m a (bar (bar b))) (CDEulerHopfInput.CDEulerHopfInput.longitude (CDEulerHopfInput.CDEulerHopfInput.ratio c d))
    (CDWeightedComparison.CDWeightedComparison.phase a b c d) (phase a b c d)).
Defined.
End Phases.
End CDWeightedEulerMiddle.
