Require CDEulerHopfInput CDWeightedComparison.
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Suspension Spaces.Spheres.
Require CDNormalizerJointMarks CDEulerActualPasting CDWeightedEulerMiddle.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerSewn.
Import CDWeightedEulerMiddle.CDWeightedEulerMiddle.
Local Notation C:=(Sphere@{Set} 1).
Local Notation bar:=HopfStage.complex_conj.
Local Notation before:=CDNormalizerJointMarks.CDNormalizerJointMarks.left_seam.
Local Notation after:=CDNormalizerJointMarks.CDNormalizerJointMarks.right_seam.
Local Notation lhs:=CDEulerActualPasting.CDEulerActualPasting.left_seam.
Local Notation rhs:=CDEulerActualPasting.CDEulerActualPasting.right_seam.
Section Comparison.
Context `{Univalence} (a b c d:C).
Let q:=CDEulerHopfInput.CDEulerHopfInput.longitude (CDEulerHopfInput.CDEulerHopfInput.ratio c d).
Definition incoming : lhs a b c d.
Proof.
  let v:=constr:(before a (bar b) q (CDWeightedComparison.CDWeightedComparison.phase a b c d) (phase a b c d)) in
  let t:=type of v in lazymatch t with _ = _ @ ap _ ?u => exact (u;v) end.
Defined.
Definition outgoing : rhs a b c d.
Proof.
  let v:=constr:(after a (bar b) q (CDWeightedComparison.CDWeightedComparison.phase a b c d) (phase a b c d)) in
  let t:=type of v in lazymatch t with _ = _ @ ap _ ?u => exact (u;v) end.
Defined.
Definition framed:=CDEulerActualPasting.CDEulerActualPasting.glued a b c d incoming outgoing.
End Comparison.
End CDNormalizerSewn.
