From HoTT Require Import Basics Types Pointed Truncations HFiber Colimits.Pushout.
From HoTT.Homotopy Require Import HSpace.
From HoTT.Spaces Require Import Spheres.
From HoTT.Axioms Require Import Univalence.
Require Import ProjectivePlane FiniteOrbitDelooping.
Require CDProjectiveCriterion CayleyDicksonAttachment DeloopedCoherence HopfStage
  MixedQuaternionicObstruction QuaternionicMultiplicationComparison SyntheticS3Delooping.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module CDProjectiveCriterionOfBS3.
Module D:=SyntheticS3Delooping.SyntheticS3Delooping.
Local Notation e := D.loop_BS3^-1*.
Local Notation A := (psphere@{Set} 3).
Local Notation m := (@hspace_op A HopfStage.sphere3_hspace).
Local Opaque orbit_diagram_delooping.
Definition geometric_criterion := ltac:(
  let package:=eval hnf in D.construction in
  lazymatch package with
  | @orbit_diagram_delooping ?ua ?X ?Y ?Z ?W ?f ?g ?tf ?tg ?l ?r ?ly ?lz ?ry ?rz ?ct =>
    pose proof (@CDProjectiveCriterion.CDProjectiveCriterion.criterion ua X Y Z W
      f g tf tg l r ly lz ry rz ct) as q;
    let qt:=type of q in lazymatch qt with
    | context [(?d ua X Y Z W f g tf tg l r ly lz ry rz ct)] =>
      unify (d ua X Y Z W f g tf tg l r ly lz ry rz ct) package
    end; exact q
  end).
Definition projected_product := ltac:(let t:=type of geometric_criterion in
  lazymatch t with (?L <-> _) => exact L end).
Local Definition from_commuting@{ub +} {B:pType@{ub}} (s:A <~>* loops B)
  (h:forall a x,s (m a x)=s a @ s x) :
  QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.agreement s.
Proof.
  intros a x.
  exact (@equiv_inj _ _ (pointed_equiv_equiv s) (equiv_isequiv (pointed_equiv_equiv s)) _ _
    (h a x @ (DeloopedCoherence.DeloopedCoherence.preserves s a x)^)).
Defined.
Definition agreement (p:projected_product) :
  QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.agreement e :=
  from_commuting e (fst geometric_criterion p).
Definition attaching_null (p:projected_product) :
  forall z:psphere@{Set} 7, point D.BS3=CayleyDicksonAttachment.cd_attaching_composite e z :=
  snd (CayleyDicksonAttachment.cd_attaching_criterion e) (agreement p).
Definition obstruction_null (p:projected_product) :=
  snd (MixedQuaternionicObstruction.MixedQuaternionicObstruction.criterion e) (agreement p).
End CDProjectiveCriterionOfBS3.
