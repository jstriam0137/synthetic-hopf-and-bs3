Require CDEulerCoordinates CDEulerUniformSquare CDProjectiveRotations.
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension
  Homotopy.HSpaceS1 Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require Import ProjectivePlane.
Require CDNormalizerWeightedEuler CDNormalizerMeridianChart CDEulerUniformSpecialization.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerCentralRectangle.
Local Notation C:=(Sphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation t:=two_point_origin@{Set Set Set _}.
Definition natural {X T:Type}{f g:X->T}(H:forall x,f x=g x){x y:X}(e:x=y):
  PathSquare (H x) (H y) (ap f e) (ap g e):=sq_path (concat_Ap H e)^.
Local Definition frozen {X Y:Type}(f:X->Y){u v:X}(p:u=v):
  sq_path (concat_1p_p1 (ap f p))^=sq_ap f (sq_path (concat_1p_p1 p)^).
Proof. destruct p. reflexivity. Defined.
Section Compose.
Context {X I T V:Type}(u:X->I)(f g:I->T)(j:T->V)(H:forall i,f i=g i)
  {x y:X}(r:x=y)(w:u x=u y)(a:ap u r=w).
Local Definition axis (f:I->T):
  ap (j o (f o u)) r=ap j (ap f w):=
  ap_compose (f o u) j r @ ap (ap j) (ap_compose u f r @ ap (ap f) a).
Definition change_parameter:
  sq_GGGG 1 1 (axis f) (axis g) (natural (fun z=>ap j (H (u z))) r)=sq_ap j (natural H w).
Proof. unfold axis. destruct a,r. exact (frozen j (H (u x))). Defined.
End Compose.
Local Definition rebase {T:Type}{x x' y y':T}{p:x=y}{q:x'=y'}{r:x=x'}{s:y=y'}
  {p' q' r' s'}(a:p=p')(b:q=q')(c:r=r')(d:s=s')(z:p@s=r@q):
  sq_GGGG a b c d (sq_path z)=sq_path ((a^ @@ d^) @ (z @ (c @@ b))).
Proof. destruct a,b,c,d. rewrite concat_1p,concat_p1. reflexivity. Defined.
Local Definition push {X T:Type}(f:X->T){x x' y y':X}{p:x=y}{q:x'=y'}{r:x=x'}{s:y=y'}
  {p' q' r' s'}(a:p=p')(b:q=q')(c:r=r')(d:s=s')(z:PathSquare p q r s):
  sq_GGGG (ap (ap f) a) (ap (ap f) b) (ap (ap f) c) (ap (ap f) d) (sq_ap f z)=
    sq_ap f (sq_GGGG a b c d z).
Proof. destruct a,b,c,d. reflexivity. Defined.
Section Actual.
Context `{Univalence}.
Let mirror:Q->Q:=functor_join negb idmap.
Let flip:Y->Y:=functor_join negb mirror.
Let reading:=@CDNormalizerMeridianChart.CDNormalizerMeridianChart.weighted_reading H.
Let cell (q:Q):=ltac:(
  let z:=constr:(reading North q (CDEulerCoordinates.CDEulerCoordinates.read q) 1) in
  let ty:=type of z in let ty':=eval cbv beta zeta delta [CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.geometry] in ty in
  lazymatch ty' with CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.paint _ _ _ _ _ _ _ _ _ _ _ ?n = _=>exact n end).
Let motion:forall z:Y,z=flip z.
Proof.
  let a:=eval cbv beta zeta delta [cell CDEulerUniformSquare.CDEulerUniformSquare.native] in (cell (joinl true)) in
  lazymatch a with context[concat_Ap ?m _]=>exact m end.
Defined.
Let n0:motion (joinl true)=CDEulerUniformSquare.CDEulerUniformSquare.arc (@joinl Bool Bool true):=ltac:(
  let z:=eval cbv beta zeta delta [cell CDEulerUniformSquare.CDEulerUniformSquare.native] in (cell (joinl true)) in
  lazymatch z with context[?h^ @@ _] => exact h end).
Let s0:motion (joinl false)=(CDEulerUniformSquare.CDEulerUniformSquare.arc (@joinl Bool Bool false))^:=ltac:(
  let z:=eval cbv beta zeta delta [cell CDEulerUniformSquare.CDEulerUniformSquare.native] in (cell (joinl true)) in
  lazymatch z with context[ap_idmap _ @@ ?h] => exact h end).
Let p0 (q:Q):ap idmap (CDEulerUniformSquare.CDEulerUniformSquare.arc q)=CDEulerUniformSquare.CDEulerUniformSquare.arc q:=ap_idmap _.
Let r0 (q:Q):ap flip (CDEulerUniformSquare.CDEulerUniformSquare.arc q)=(CDEulerUniformSquare.CDEulerUniformSquare.arc (mirror q))^:=CDEulerUniformSquare.CDEulerUniformSquare.arc_flip mirror q.
Definition native_naturality (q:Q):
  sq_GGGG n0 s0 (p0 q) (r0 q) (natural motion (CDEulerUniformSquare.CDEulerUniformSquare.arc q))=cell q.
Proof. apply rebase. Defined.
Let painted (p:C):Y->Susp C:=ltac:(
  let v:=constr:(reading p (joinl true:Q) North 1) in
  let ty:=type of v in let e:=eval cbv beta iota zeta delta [CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.geometry CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.axial pr1] in ty in
  lazymatch e with CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.paint ?f _ _ _ _ _ _ _ _ _ _ _ = _=>exact f end).
Let xarc (a:C):Q->Q:=ltac:(
  let f:=eval cbv beta iota zeta delta [painted] in (painted a) in
  lazymatch f with context[functor_join idmap ?r]=>exact r end).
Local Opaque CDProjectiveRotations.CDProjectiveRotations.rotate CDEulerUniformSquare.CDEulerUniformSquare.native.
Let zoom (s:C):Y->Y:=functor_join idmap (xarc s).
Let turn_arc (s:C)(q:Q):ap (zoom s) (CDEulerUniformSquare.CDEulerUniformSquare.arc q)=CDEulerUniformSquare.CDEulerUniformSquare.arc (xarc s q).
Proof. unfold CDEulerUniformSquare.CDEulerUniformSquare.arc,zigzag. rewrite ap_pp,ap_V,!functor_join_beta_jglue. reflexivity. Defined.
Let selected (p a:C)(v:Y):=ap (painted p) (motion (zoom a v)).
Definition central_rectangle (p a:C)(q:Q):
  sq_GGGG (ap (ap (painted p)) n0) (ap (ap (painted p)) s0)
    (ap (ap (painted p)) (p0 (xarc a q))) (ap (ap (painted p)) (r0 (xarc a q)))
    (sq_GGGG 1 1
      (axis (zoom a) (painted p) (CDEulerUniformSquare.CDEulerUniformSquare.arc q) _ (turn_arc a q) idmap)
      (axis (zoom a) (painted p) (CDEulerUniformSquare.CDEulerUniformSquare.arc q) _ (turn_arc a q) flip)
      (natural (selected p a) (CDEulerUniformSquare.CDEulerUniformSquare.arc q))) =
  sq_ap (painted p) (cell (xarc a q)).
Proof.
  refine (ap (sq_GGGG _ _ _ _)
    (change_parameter (zoom a) idmap flip (painted p) motion _ _ (turn_arc a q)) @ _).
  refine (push (painted p) n0 s0 (p0 _) (r0 _) (natural motion _) @ _).
  exact (ap (sq_ap (painted p)) (native_naturality _)).
Defined.
Definition central:=selected.
Let relabel (f:Bool->Bool)(v:Y):Y:=functor_join f (functor_join f (idmap:Bool->Bool)) v.
Let sign:=ltac:(let m:=eval cbv beta zeta delta [motion] in motion in
  lazymatch m with fun z=>(ap _ ?sg^ @ _)^=>exact sg end).
Let raw:=ltac:(let ty:=type of sign in lazymatch ty with ?r=_=>exact r end).
Let source_sweep:=ltac:(let m:=eval cbv beta zeta delta [motion] in motion in
  lazymatch m with fun z=>(_ @ ?sw z)^=>exact sw end).
Let authentic:=ltac:(
  let k:=constr:(@CDEulerUniformSpecialization.CDEulerUniformSpecialization.actual_sweep H) in
  let ty:=type of k in lazymatch ty with forall z,?sw z = _=>unify sw source_sweep;exact k end).
Let actual:=ltac:(let ty:=type of authentic in lazymatch ty with forall z,_ = ?sw z=>exact sw end).
Let adjust (v:Y):=ap (fun f:Bool->Bool=>relabel f v) sign.
Local Opaque join_assoc_nat functor2_join functor_join_idmap CDProjectiveRotations.CDProjectiveRotations.square_sweep.
Definition core_motion (z:Y):motion z=(actual z)^ @ adjust z.
Proof.
  unfold motion. cbn beta. rewrite inv_pp.
  apply (ap011 concat).
  - exact (ap inverse (authentic z)).
  - unfold adjust,relabel. rewrite ap_V,inv_V. reflexivity.
Defined.
Definition selected_motion (p a:C)(v:Y):
  selected p a v=ap (painted p) (actual (zoom a v))^ @ ap (painted p) (adjust (zoom a v)) :=
  ap (ap (painted p)) (core_motion (zoom a v)) @ ap_pp (painted p) _ _.
Let core_cell (p a:C)(q:Q):=ltac:(let proof:=constr:(central_rectangle p a q) in
  let ty:=type of proof in lazymatch ty with ?w=_=>exact w end).
Definition marked_rectangle (p a:C)(q:Q)(s:C)(h:CDEulerCoordinates.CDEulerCoordinates.read (xarc a q)=s):=ltac:(
  let v:=constr:(reading p (xarc a q) s h) in let ty:=type of v in
  let ty':=eval cbv beta iota zeta delta [CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.geometry CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.paint CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.axial CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.extend_mark CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.mark fst snd pr1 pr2] in ty in
  lazymatch ty' with @map_oriented_square _ _ ?f _ _ _ _ _ ?v1 _ ?v3 _ _ _ _ ?b0 ?b1 ?b2 ?b3 ?n = _ =>
      exact (sq_GGGG b0 (ap_V f v1 @ ap inverse b1) b2 (ap_V f v3 @ ap inverse b3)
        (core_cell p a q))
    end).
Definition computes (p a:C)(q:Q)(s:C)(h:CDEulerCoordinates.CDEulerCoordinates.read (xarc a q)=s):
  marked_rectangle p a q s h=ltac:(let ty:=type of (reading p (xarc a q) s h) in
    lazymatch ty with _ = ?e =>exact e end).
Proof.
  refine (_ @ reading p (xarc a q) s h).
  unfold marked_rectangle. apply (ap (sq_GGGG _ _ _ _)).
  exact (central_rectangle p a q).
Defined.
End Actual.
End CDNormalizerCentralRectangle.
