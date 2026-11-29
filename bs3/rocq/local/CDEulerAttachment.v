(** The angular comparison has this exact consequence for the public attaching map. *)
From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Axioms Require Import Univalence.
Require CDProjectiveCriterionOfBS3 CDEulerComparison MixedQuaternionicObstruction.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module CDEulerAttachment.
Local Notation P:=CDProjectiveCriterionOfBS3.CDProjectiveCriterionOfBS3.projected_product.
Local Notation native:=CDEulerComparison.CDEulerComparison.projected_input.
(* Elaborate against the universe of the orbit construction before extracting
   the hypothesis used by the signed computation. *)
Definition project:=ltac:(
  let w:=constr:(fun h=>(_; native h):P) in exact w).
Definition comparison:=ltac:(let t:=type of project in
  lazymatch t with forall (_:?h), _=>exact h end).
Definition attaching_null (h:comparison):=
  CDProjectiveCriterionOfBS3.CDProjectiveCriterionOfBS3.attaching_null (project h).
Definition difference_zero (h:merely comparison):=
  snd (MixedQuaternionicObstruction.MixedQuaternionicObstruction.class_criterion
    SyntheticS3Delooping.SyntheticS3Delooping.loop_BS3^-1*)
  (Trunc_functor (-1) (fun v=>CDProjectiveCriterionOfBS3.CDProjectiveCriterionOfBS3.agreement (project v)) h).
End CDEulerAttachment.
