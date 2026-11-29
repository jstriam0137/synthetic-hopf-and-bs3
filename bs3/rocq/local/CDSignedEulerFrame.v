From HoTT Require Import Basics Types Pointed Truncations Cubical.PathSquare
  Homotopy.Join.Core Homotopy.Suspension Homotopy.HSpace Spaces.Spheres.
From Octonionic Require Import JoinRec2Naturality.
Require CDSignedJoinInput CDSignedAngularDiagram CDEulerEdgeCylinder CDEulerHopfInput CDWeightedComparison HopfStage.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDSignedEulerFrame.
Local Notation input_computes:=CDSignedJoinInput.CDSignedJoinInput.computes.
Local Notation angular_raw:=CDSignedAngularDiagram.CDSignedAngularDiagram.raw.
Local Notation angular_frame:=CDSignedAngularDiagram.CDSignedAngularDiagram.framed.
Local Notation angular_weighted:=CDSignedAngularDiagram.CDSignedAngularDiagram.weighted.
Local Notation weighted_frame:=CDWeightedComparison.CDWeightedComparison.weighted.
Local Notation weighted_diagram:=CDWeightedComparison.CDWeightedComparison.euler_diagram.
Local Notation weighted_evaluation:=CDWeightedComparison.CDWeightedComparison.evaluation.
Local Notation C:=(Sphere@{Set} 1).
Local Notation J:=(Join@{Set Set Set} C C).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation bar:=HopfStage.complex_conj.
Local Notation north:=(@North C).
Local Notation south:=(@South C).
Section Evaluation.
Context `{Univalence}.
Let normalized:=CDEulerEdgeCylinder.CDEulerEdgeCylinder.normalized.
Let l (a:C):Y->Susp C:=normalized (joinl a).
Let r (b:C):Y->Susp C:=normalized (joinr b).
Definition edge (a b:C):l a==r b:=CDEulerEdgeCylinder.CDEulerEdgeCylinder.normalized_edge a (bar b).
Definition column_north (a b:C):north=south:=edge a b (joinl true).
Definition column_south (a b:C):south=north:=edge a b (joinl false).
Definition real_row (a:C)(q:Q):north=south:=ap (l a) (CDEulerHopfInput.CDEulerHopfInput.arc q).
Definition imaginary_row (b:C)(q:Q):south=north:=ap (r b) (CDEulerHopfInput.CDEulerHopfInput.arc q).
Definition native (a b:C)(q:Q):real_row a q @ column_south a b = column_north a b @ imaginary_row b q :=
  concat_Ap (edge a b) (CDEulerHopfInput.CDEulerHopfInput.arc q).
Let raw:=angular_raw column_north column_south real_row imaginary_row native.
Definition computes (a x:J):evaluate_join2 raw a x=CDEulerHopfInput.CDEulerHopfInput.action a x.
Proof.
  refine (_ @ (CDEulerEdgeCylinder.CDEulerEdgeCylinder.actual_action a x)^).
  exact (input_computes CDEulerHopfInput.CDEulerHopfInput.input (fun c d=>CDEulerHopfInput.CDEulerHopfInput.arc (CDEulerHopfInput.CDEulerHopfInput.longitude (CDEulerHopfInput.CDEulerHopfInput.ratio c d))) CDEulerHopfInput.CDEulerHopfInput.input_edge l r edge a x).
Defined.
Local Opaque column_north column_south real_row imaginary_row native.
Context (top bottom:C->C->C)(left right:C->Q->C).
(** Keep all four path markings at the universe instance of the single
    normalized edge used in the raw diagram. *)
Let eval_weighted:=weighted_evaluation.
Let specialize:=ltac:(let ty:=type of (computes (joinl North) (joinl North)) in
  lazymatch ty with evaluate_join2 ?z _ _ = _ =>
    let zr:=eval unfold raw in z in
    lazymatch zr with ?f ?n ?s ?x ?y ?v =>
      let w:=constr:(angular_weighted n s x y v top bottom left right) in
      let wt:=type of w in lazymatch wt with forall _ _ _ _ _, ?f' _ _ _ _ _ = ?mk ?ew =>
        let rt:=type of eval_weighted in
        lazymatch rt with _ (_ (forall a x,evaluate_join2 (?mk' ?ew') a x = _)) =>
          unify f f'; unify mk mk'; unify ew ew'; exact w end end end end).
Let top_marks:=ltac:(let ty:=type of specialize in
  lazymatch ty with forall (_:?m), _=>exact m end).
Let bottom_marks:=ltac:(let ty:=type of specialize in
  lazymatch ty with forall _ (_:?m), _=>exact m end).
Let left_marks:=ltac:(let ty:=type of specialize in
  lazymatch ty with forall _ _ (_:?m), _=>exact m end).
Let right_marks:=ltac:(let ty:=type of specialize in
  lazymatch ty with forall _ _ _ (_:?m), _=>exact m end).
Context (mt:top_marks)(mb:bottom_marks)(ml:left_marks)(mr:right_marks).
Let marked_specialization:=specialize mt mb ml mr.
Definition condition:=ltac:(let ty:=type of marked_specialization in
  lazymatch ty with forall (_:?cond), _=>exact cond end).
Definition identifies (h:condition):=marked_specialization h.
Definition comparison:=ltac:(let ty:=type of eval_weighted in
  lazymatch ty with _ (_ (forall a x,_ = ?read (?op a x))) =>
    exact (forall a x:J,CDEulerHopfInput.CDEulerHopfInput.action a x=read (op a x)) end).
Local Opaque evaluate_join2 angular_raw weighted_diagram CDLongitudeDiagram.CDLongitudeDiagram.data
  CDEulerHopfInput.CDEulerHopfInput.action CDEulerHopfInput.CDEulerHopfInput.ratio CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.draw HopfStage.join_circle_hspace.
Let target:=ltac:(let t:=type of eval_weighted in lazymatch t with _ (_ ?p) => exact p end).
Definition chosen_agreement (h:condition)(h0:target):comparison.
Proof.
  intros a x.
  pose (p:=computes a x).
  pose (m:=ap (fun d=>evaluate_join2 d a x) (identifies h)).
  pose (target_path:=h0 a x).
  refine (p^ @ _).
  refine (m @ _).
  exact target_path.
Defined.
Definition agreement (h:condition):merely comparison:=
  Trunc_functor (-1) (chosen_agreement h) eval_weighted.
End Evaluation.
End CDSignedEulerFrame.
