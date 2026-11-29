Require CDEulerCoordinates CDEulerHopfInput CDNormalizerMeridianChart CDProjectiveRotations.
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension
  Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDNormalizerReadBack CDNormalizerCentralRectangle CDNormalizerAxisMarks
  CDEulerExteriorCalculus CDJoinedCorrection CDNormalizerReverseMarks.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerJointMarks.
Import CDNormalizerAxisMarks.CDNormalizerAxisMarks.
Import CDEulerExteriorCalculus.CDEulerExteriorCalculus.
Import CDNormalizerReadBack.CDNormalizerReadBack.
Import CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.
Import CDNormalizerReverseMarks.CDNormalizerReverseMarks.
Local Notation axis:=CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.axis.
Definition positive_calc {X Y Z W:Type}(f:X->Y)(g:Y->Z)(t:Z->W){x y:X}(p:x=y)
  {q:f x=f y}{r:g (f x)=g (f y)}{s s' s'':t (g (f x))=t (g (f y))}
  (a:ap f p=q)(b:ap g q=r)(c:ap t r=s)(h:s=s')(j:s'=s''):
  (axis f (t o g) p q a idmap @ ap (ap (t o g)) (ap_idmap q)) @
    ((chain g t q b c @ h) @ j)=
  (ap_compose (g o f) t p @ (ap (ap t) (chain f g p a b) @ c)) @ (h @ j).
Proof. destruct a,b,c,h,j,p. reflexivity. Defined.

Local Notation T:=(Sphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation O:=two_point_origin@{Set Set Set _}.
Section Seams.
Context `{Univalence}.
Local Opaque CDProjectiveRotations.CDProjectiveRotations.rotate.
Local Ltac head_of_rotate t:=
  lazymatch t with ?f _ => head_of_rotate f | _=>t end.
(** Share the universe instance of rotation between both charts and the
    cellular middle.  The outgoing chart uses rotation twice. *)
Let components:=ltac:(
  let m:=constr:(@marked_rectangle H) in
  let z:=constr:(@before H) in let zz:=constr:(@after H) in
  let angle:=constr:(@CDEulerCoordinates.CDEulerCoordinates.rotation_coordinate H) in
  let ty:=type of m in lazymatch ty with forall p a q s, _ (?rho a q) = s -> _=>
  let rx:=eval cbv beta zeta in rho in
  lazymatch rx with fun x=>?r1 _ x=>
  let head1:=head_of_rotate r1 in
  let prec:=type of (z North North (joinl true)) in
  lazymatch prec with @equiv_fun _ _ (_ _ _ _ ?e) _ = _=>
  let t:=type of e in lazymatch t with _ = merid (_ (?r2 _ _ _))=>
  let head2:=head_of_rotate r2 in unify head1 head2;
  let ang:=type of angle in lazymatch ang with forall p q, _ (?r3 _ p q) = _=>
  let head3:=head_of_rotate r3 in unify head1 head3;
  let postc:=type of (zz North North (joinl true)) in
  lazymatch postc with @equiv_fun _ _ (_ _ _ ?xp _) _ = _ =>
  let v:=type of xp in
  let vt:=eval cbv beta zeta delta [CDSignedNegativeExterior.CDSignedNegativeExterior.source_angle] in v in
  lazymatch vt with _ = (merid (_ (?r4 _ _ (_ (?r5 _ _ _)))))^ =>
  let head4:=head_of_rotate r4 in unify head1 head4;
  let head5:=head_of_rotate r5 in unify head1 head5;
  exact (m,(z,(zz,angle))) end end end end end end end).
Let marked:=fst components.
Let rot:=ltac:(let ty:=type of marked in lazymatch ty with
  forall p a q s, _ (?rho a q) = s -> _=>exact rho end).
Let start:=fst (snd components).
Let stop:=fst (snd (snd components)).
Let Z (s:T):Y->Y:=functor_join idmap (rot s).
Let phase (a b:T):=sgop_s1 a (HopfStage.complex_conj b).
Let outer (a b:T):=sgop_s1 a b.
Let weight (p:T):=sgop_s1 (HopfStage.complex_conj p).
Let inner_left (a b:T)(q:Q)(s:T)(h:CDEulerCoordinates.CDEulerCoordinates.read (rot (phase a b) q)=s):=ltac:(
  let w:=constr:(marked (outer a b) (phase a b) q s h) in
  let u:=eval cbv beta iota zeta delta [marked components fst marked_rectangle] in w in
  lazymatch u with @equiv_fun _ _ (_ _ _ ?t2 _)
    (@equiv_fun _ _ (_ _ _ ?t1 _) (@equiv_fun _ _ (_ _ _ ?t0 _) _)) =>
    exact ((t0 @ t1) @ t2) end).
Let before_right (a b:T)(q:Q):=ltac:(let v:=type of (start a b q) in
  lazymatch v with @equiv_fun _ _ (_ _ _ _ ?r) _ = _=>exact r end).
Local Ltac read_positive_mark m k:=
  let v:=eval cbv beta zeta delta [CDNormalizerMeridianChart.CDNormalizerMeridianChart.explicit] in m in
  lazymatch v with _ @ ap merid ?j=>exact (j @ k) end.
Let left_angle (a b:T)(q:Q)(s:T)(h:CDEulerCoordinates.CDEulerCoordinates.read (rot (phase a b) q)=s):=ltac:(
  let u:=eval cbv beta delta [inner_left] in (inner_left a b q s h) in
  lazymatch u with _ @ (?m @ ap merid ?k)=>read_positive_mark m k end).
Local Opaque functor_join functor_susp join_to_susp sgop_s1 HopfStage.complex_conj CDEulerCoordinates.CDEulerCoordinates.read.
Definition left_seam (a b:T)(q:Q)(s:T)(h:CDEulerCoordinates.CDEulerCoordinates.read (rot (phase a b) q)=s):
  inner_left a b q s h=before_right a b q @ ap merid (left_angle a b q s h).
Proof.
  unfold inner_left,before_right,left_angle.
  lazymatch goal with |- _ = _ @ ap merid (?e @ ?d) => rewrite (ap_pp merid e d) end.
  lazymatch goal with |- (_ @ (?m @ ?l)) = _ => lazymatch m with
    CDNormalizerMeridianChart.CDNormalizerMeridianChart.explicit ?p ?q => rewrite (outer_mark p q) end end.
  rewrite (sequential idmap (rot (phase a b)) idmap (rot (outer a b)) true false q).
  pose (i:=raw_normal (Z (phase a b)) (jglue true q) (jglue false q)
    (functor_join_beta_jglue idmap (rot (phase a b)) true q)
    (functor_join_beta_jglue idmap (rot (phase a b)) false q)).
  lazymatch goal with |- (axis ?f ?j ?p ?y ?a idmap @ ?g) @ ?m = _ =>
    refine (ap (fun x=>(axis f j p y x idmap @ g) @ m) i @ _)
  end.
  lazymatch goal with |- ((_ @ _) @ ((?k @ ?h1) @ ?h2)) = _ =>
    let q1:=constr:(rot (phase a b) q) in
    exact (positive_calc (Z (phase a b)) (Z (outer a b)) CDEulerHopfInput.CDEulerHopfInput.read (CDEulerHopfInput.CDEulerHopfInput.arc q)
      (CDJoinedCorrection.CDJoinedCorrection.normalized_beta idmap (rot (phase a b)) true false q)
      (CDJoinedCorrection.CDJoinedCorrection.normalized_beta idmap (rot (outer a b)) true false q1)
      (CDEulerHopfInput.CDEulerHopfInput.arc_read (rot (outer a b) q1)) h1 h2)
  end.
Defined.
Definition left_of_center:=inner_left.
Definition right_of_pre:=before_right.
Definition center_angle:=left_angle.
Let inner_right (a b:T)(q:Q)(s:T)(h:CDEulerCoordinates.CDEulerCoordinates.read (rot (phase a b) q)=s):=ltac:(
  let w:=constr:(marked (outer a b) (phase a b) q s h) in
  let u:=eval cbv beta iota zeta delta [marked components fst marked_rectangle] in w in
  lazymatch u with @equiv_fun _ _ (_ _ _ _ ?t2)
    (@equiv_fun _ _ (_ _ _ _ ?t1) (@equiv_fun _ _ (_ _ _ _ ?t0) _)) =>
    exact ((t0 @ t1) @ t2) end).
Let after_left (a b:T)(q:Q):=ltac:(let v:=type of (stop a b q) in
  lazymatch v with @equiv_fun _ _ (_ _ _ ?l _) _ = _=>exact l end).
Let right_angle (a b:T)(q:Q)(s:T)(h:CDEulerCoordinates.CDEulerCoordinates.read (rot (phase a b) q)=s):=ltac:(
  let u:=eval cbv beta delta [inner_right] in (inner_right a b q s h) in
  lazymatch u with _ @ (_ @ ap inverse (?m @ ap merid ?k))=>read_positive_mark m k end).
Let mirror:Q->Q:=functor_join negb idmap.
Definition right_seam (a b:T)(q:Q)(s:T)(h:CDEulerCoordinates.CDEulerCoordinates.read (rot (phase a b) q)=s):
  inner_right a b q s h=after_left a b q @ ap (fun u:T=>(merid u)^) (right_angle a b q s h).
Proof.
  unfold inner_right,after_left,right_angle.
  lazymatch goal with |- _ = _ @ ap _ (?e @ ?d) =>
    rewrite (ap_compose (@merid T) inverse (e@d)),(ap_pp merid e d) end.
  lazymatch goal with |- _ @ (_ @ ap inverse (?m @ ?l)) = _ =>
    lazymatch m with CDNormalizerMeridianChart.CDNormalizerMeridianChart.explicit ?p ?r => rewrite (outer_mark p r) end end.
  unfold CDSignedNegativeExterior.CDSignedNegativeExterior.source_mark.
  rewrite (sequential idmap (rot (phase a b)) negb mirror true false q).
  pose (i:=raw_normal (Z (phase a b)) (jglue true q) (jglue false q)
    (functor_join_beta_jglue idmap (rot (phase a b)) true q)
    (functor_join_beta_jglue idmap (rot (phase a b)) false q)).
  lazymatch goal with |- (axis ?f ?j ?p ?y ?a ?fl @ ?g) @ ?m = _ =>
    refine (ap (fun x=>(axis f j p y x fl @ g) @ m) i @ _)
  end.
  rewrite (flip mirror (rot (phase a b) q)).
  lazymatch goal with |- _ @ (_ @ ap inverse ((?mm @ ?hi) @ ?hk)) = _ =>
    let t:=constr:(rot (phase a b) q) in let r:=constr:(mirror t) in let s:=constr:(rot (outer a b) r) in
    exact (negative_calc (Z (phase a b)) (functor_join negb mirror) (Z (outer a b)) CDEulerHopfInput.CDEulerHopfInput.read (CDEulerHopfInput.CDEulerHopfInput.arc q)
      (CDJoinedCorrection.CDJoinedCorrection.normalized_beta idmap (rot (phase a b)) true false q)
      (CDJoinedCorrection.CDJoinedCorrection.normalized_beta negb mirror true false t) (reverse (jglue false r) (jglue true r))
      (CDJoinedCorrection.CDJoinedCorrection.normalized_beta idmap (rot (outer a b)) false true r)
      (CDJoinedCorrection.CDJoinedCorrection.normalized_beta idmap (rot (outer a b)) true false r)
      (reverse (jglue false s) (jglue true s))
      (normalized_reverse (Z (outer a b)) (jglue true r) (jglue false r)
        (functor_join_beta_jglue idmap (rot (outer a b)) true r)
        (functor_join_beta_jglue idmap (rot (outer a b)) false r))
      (CDEulerHopfInput.CDEulerHopfInput.arc_read s) hi hk)
  end.
Defined.
Definition right_of_center:=inner_right.
Definition left_of_post:=after_left.
Definition reflected_angle:=right_angle.
End Seams.
End CDNormalizerJointMarks.
