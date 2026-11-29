From HoTT Require Import Basics Types Truncations Cubical.PathSquare Homotopy.Join
  Homotopy.Suspension Spaces.Spheres.
Require CDActualSignedMarkings CDNormalizerSewn CDSignedEulerFrame.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDActualSignedFrame.
Local Notation C:=(Sphere@{Set} 1).
Local Notation marks:=CDActualSignedMarkings.CDActualSignedMarkings.condition.
Local Notation top:=CDActualSignedMarkings.CDActualSignedMarkings.top.
Local Notation bottom:=CDActualSignedMarkings.CDActualSignedMarkings.bottom.
Local Notation left:=CDActualSignedMarkings.CDActualSignedMarkings.left.
Local Notation right:=CDActualSignedMarkings.CDActualSignedMarkings.right.
Local Notation mt:=CDActualSignedMarkings.CDActualSignedMarkings.mark_top.
Local Notation mb:=CDActualSignedMarkings.CDActualSignedMarkings.mark_bottom.
Local Notation ml:=CDActualSignedMarkings.CDActualSignedMarkings.mark_left.
Local Notation mr:=CDActualSignedMarkings.CDActualSignedMarkings.mark_right.
Local Notation frame:=CDSignedAngularDiagram.CDSignedAngularDiagram.framed.
Local Notation mark:=CDSignedAngularDiagram.CDSignedAngularDiagram.marked.
Local Notation N:=CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.square_at.
Local Opaque CDDirectExteriorMarks.CDDirectExteriorMarks.top CDDirectExteriorMarks.CDDirectExteriorMarks.bottom
  CDWeightedComparison.CDWeightedComparison.weighted CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_longitude
  CDEulerHopfInput.CDEulerHopfInput.read CDProjectiveRotations.CDProjectiveRotations.rotate
  ProjectivePlane.two_point_origin HSpaceS1.sgop_s1 functor_join merid ap zigzag sq_GGGG sq_path.
Section Comparison.
Context `{Univalence}.
Definition spectator_free:marks.
Proof.
  intros a b c d.
  let s:=constr:(CDNormalizerSewn.CDNormalizerSewn.framed a b c d) in
  let ty:=type of s in
  lazymatch ty with ?l0 = ?r0 =>
  lazymatch goal with |- ?l1 = ?r1 =>
    unify r0 r1; idtac "weighted";
    let shown:=eval cbv beta zeta iota delta [frame mark] in l1 in
    lazymatch l0 with @exist _ _ ((?t0,?b0),(?x0,?y0)) ?s0 =>
    lazymatch shown with @exist _ _ ((?t1,?b1),(?x1,?y1)) ?s1 =>
      unify t0 t1; idtac "north"; unify b0 b1; idtac "south";
      unify x0 x1; idtac "real"; unify y0 y1; idtac "imaginary";
      lazymatch s0 with @equiv_fun _ _ (_ ?u0 ?v0 ?w0 ?z0) ?c0 =>
      lazymatch s1 with @equiv_fun _ _ (_ ?u1 ?v1 ?w1 ?z1) ?c1 =>
        unify u0 u1; idtac "north edge"; unify v0 v1; idtac "south edge";
        unify w0 w1; idtac "real edge"; unify z0 z1; idtac "imaginary edge";
        unify c0 c1; idtac "native square"; exact s end end end end end end.
Defined.
Definition agreement:=CDSignedEulerFrame.CDSignedEulerFrame.agreement top bottom left right mt mb ml mr spectator_free.
Definition identifies:=CDSignedEulerFrame.CDSignedEulerFrame.identifies top bottom left right mt mb ml mr spectator_free.
Definition chosen_agreement:=CDSignedEulerFrame.CDSignedEulerFrame.chosen_agreement top bottom left right mt mb ml mr spectator_free.
End Comparison.
End CDActualSignedFrame.
