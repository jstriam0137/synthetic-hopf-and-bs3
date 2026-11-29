Require CDEulerCoordinates CDProjectiveRotations.
From HoTT Require Import Basics Types Pointed Homotopy.Join Homotopy.Suspension
  Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDEulerHopfInput.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDEulerWeightedRows.
Local Notation C:=(Sphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation J:=(Join@{Set Set Set} C C).
Local Notation O2:=two_point_origin@{Set Set Set _}.
Local Notation m:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Local Definition pole (i:Bool):=CDEulerHopfInput.CDEulerHopfInput.read (@joinl Bool Q i).
Local Definition read_arc (f:Q->Q)(q:Q):
  ap (CDEulerHopfInput.CDEulerHopfInput.read o functor_join (idmap:Bool->Bool) f) (CDEulerHopfInput.CDEulerHopfInput.arc q)=merid (CDEulerCoordinates.CDEulerCoordinates.read (f q)).
Proof.
  rewrite (ap_compose (functor_join _ _) CDEulerHopfInput.CDEulerHopfInput.read).
  refine (ap (ap CDEulerHopfInput.CDEulerHopfInput.read) _ @ CDEulerHopfInput.CDEulerHopfInput.arc_read (f q)). unfold CDEulerHopfInput.CDEulerHopfInput.arc,zigzag.
  exact (ap_pp _ _ _ @ (functor_join_beta_jglue idmap f true q @@
    (ap_V _ _ @ ap inverse (functor_join_beta_jglue idmap f false q)))).
Defined.
Local Definition reflected_arc (raw:Bool->Bool)(e:raw=negb)(f g:Q->Q)(q:Q):
  (ap pole (ap10 e true))^ @
  ap ((CDEulerHopfInput.CDEulerHopfInput.read o functor_join (idmap:Bool->Bool) f) o functor_join raw g) (CDEulerHopfInput.CDEulerHopfInput.arc q) @
  ap pole (ap10 e false) = (merid (CDEulerCoordinates.CDEulerCoordinates.read (f (g q))))^.
Proof.
  destruct e^. rewrite (ap_compose (functor_join negb g) (CDEulerHopfInput.CDEulerHopfInput.read o functor_join idmap f)).
  rewrite (path_ishprop (ap10 e true) 1), (path_ishprop (ap10 e false) 1),concat_1p,concat_p1.
  assert (w:ap (functor_join negb g) (CDEulerHopfInput.CDEulerHopfInput.arc q)=(CDEulerHopfInput.CDEulerHopfInput.arc (g q))^).
  { unfold CDEulerHopfInput.CDEulerHopfInput.arc,zigzag. rewrite inv_pp,inv_V.
    exact (ap_pp _ _ _ @ (functor_join_beta_jglue negb g true q @@
      (ap_V _ _ @ ap inverse (functor_join_beta_jglue negb g false q)))). }
  rewrite w,ap_V. exact (ap inverse (read_arc f (g q))).
Defined.
Section Actual.
Context `{Univalence}.
Local Notation rawflip:=(ltac:(let t:=type of CDProjectiveRotations.CDProjectiveRotations.origin_flip in lazymatch t with ?r=negb=>exact r end)).
Local Notation lon c d:=(CDEulerHopfInput.CDEulerHopfInput.longitude (CDEulerHopfInput.CDEulerHopfInput.ratio c d)).
Definition real_edge (a c d:C):
  ap (CDEulerHopfInput.CDEulerHopfInput.action (joinl a)) (jglue c d)=merid (CDEulerCoordinates.CDEulerCoordinates.read (CDProjectiveRotations.CDProjectiveRotations.rotate O2 (m a a) (lon c d))).
Proof.
  change (ap ((CDEulerHopfInput.CDEulerHopfInput.read o functor_join idmap (CDProjectiveRotations.CDProjectiveRotations.rotate O2 (m a a))) o CDEulerHopfInput.CDEulerHopfInput.input) (jglue c d)=
    merid (CDEulerCoordinates.CDEulerCoordinates.read (CDProjectiveRotations.CDProjectiveRotations.rotate O2 (m a a) (lon c d)))).
  let f:=constr:(CDProjectiveRotations.CDProjectiveRotations.rotate O2 (m a a)) in
  let g:=constr:(CDEulerHopfInput.CDEulerHopfInput.read o functor_join (idmap:Bool->Bool) f) in
  exact (ap_compose CDEulerHopfInput.CDEulerHopfInput.input g (jglue c d) @ ap (ap g) (CDEulerHopfInput.CDEulerHopfInput.input_edge c d) @ read_arc f (lon c d)).
Defined.
Definition imaginary_edge (b c d:C):
  (ap pole (ap10 CDProjectiveRotations.CDProjectiveRotations.origin_flip true))^ @ ap (CDEulerHopfInput.CDEulerHopfInput.action (joinr b)) (jglue c d) @
   ap pole (ap10 CDProjectiveRotations.CDProjectiveRotations.origin_flip false) =
   (merid (CDEulerCoordinates.CDEulerCoordinates.read (CDProjectiveRotations.CDProjectiveRotations.rotate O2 (m (bar b) (bar b)) (functor_join rawflip idmap (lon c d)))))^.
Proof.
  let f:=constr:(CDProjectiveRotations.CDProjectiveRotations.rotate O2 (m (bar b) (bar b))) in
  let r:=constr:(rawflip:Bool->Bool) in let g:=constr:(functor_join r (idmap:Bool->Bool)) in
  lazymatch goal with |- ?l @ _ @ ?h = ?rhs =>
    change (l @ ap (((CDEulerHopfInput.CDEulerHopfInput.read o functor_join idmap f) o functor_join r g) o CDEulerHopfInput.CDEulerHopfInput.input)
      (jglue c d) @ h=rhs) end.
  lazymatch goal with |- (?s @ ap (?g o CDEulerHopfInput.CDEulerHopfInput.input) ?p) @ ?t = _ =>
    refine (whiskerR (whiskerL s (ap_compose CDEulerHopfInput.CDEulerHopfInput.input g p @ ap (ap g) (CDEulerHopfInput.CDEulerHopfInput.input_edge c d))) t @ _) end.
  apply reflected_arc.
Defined.
End Actual.
End CDEulerWeightedRows.
