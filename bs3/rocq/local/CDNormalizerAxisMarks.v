Require CDEulerCoordinates CDEulerUniformSquare CDProjectiveRotations.
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Suspension Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDNormalizerMeridianChart CDNormalizerCentralRectangle CDJoinedCorrection CDEulerHopfInput.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerAxisMarks.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation C:=(Sphere@{Set} 1).

Section Pairs.
Context {X Y:Type}(F:X->Y){a b c:X}(p:a=c)(q:b=c)
  {r:F a=F c}{s:F b=F c}(l:ap F p=r)(h:ap F q=s).
Definition raw:ap F (p@q^)=r@s^.
Proof. rewrite ap_pp,ap_V,l,h. reflexivity. Defined.
Definition opposite:ap F (p@q^)=(s@r^)^.
Proof. rewrite ap_pp,ap_V,l,h,inv_pp,inv_V. reflexivity. Defined.
Definition raw_normal:raw=CDJoinedCorrection.CDJoinedCorrection.pair_path F p q @ (l @@ ap inverse h).
Proof. unfold raw. destruct l,h,p,q. reflexivity. Defined.
End Pairs.
Definition reverse {T:Type}{a b c:T}(r:a=c)(s:b=c):r@s^=(s@r^)^.
Proof. rewrite inv_pp,inv_V. reflexivity. Defined.
Section Opposite.
Context {X Y:Type}(F:X->Y){a b c:X}(p:a=c)(q:b=c)
  {r:F a=F c}{s:F b=F c}(l:ap F p=r)(h:ap F q=s).
Definition opposite_normal:opposite F p q l h=(CDJoinedCorrection.CDJoinedCorrection.pair_path F p q @ (l @@ ap inverse h)) @ reverse r s.
Proof. destruct l,h,p,q. reflexivity. Defined.
End Opposite.
Definition flip (f:Q->Q)(q:Q):CDEulerUniformSquare.CDEulerUniformSquare.arc_flip f q=
  CDJoinedCorrection.CDJoinedCorrection.normalized_beta negb f true false q @ reverse (jglue false (f q)) (jglue true (f q)).
Proof.
  exact (opposite_normal (functor_join negb f) (jglue true q) (jglue false q)
    (functor_join_beta_jglue negb f true q) (functor_join_beta_jglue negb f false q)).
Defined.
Section Chart.
Context `{Univalence}.
Local Notation O:=two_point_origin@{Set Set Set _}.
Let rot (p:C):Q->Q:=CDProjectiveRotations.CDProjectiveRotations.rotate O p.
Let Z (p:C):Y->Y:=functor_join idmap (rot p).
Definition outer_mark (p:C)(q:Q): CDNormalizerMeridianChart.CDNormalizerMeridianChart.explicit p q =
  ap_compose (Z p) CDEulerHopfInput.CDEulerHopfInput.read (CDEulerHopfInput.CDEulerHopfInput.arc q) @ ap (ap CDEulerHopfInput.CDEulerHopfInput.read) (CDJoinedCorrection.CDJoinedCorrection.normalized_beta idmap (rot p) true false q) @
    CDEulerHopfInput.CDEulerHopfInput.arc_read (rot p q) @ ap merid (CDEulerCoordinates.CDEulerCoordinates.rotation_coordinate p q).
Proof.
  pose (b:=raw_normal (Z p) (jglue true q) (jglue false q)
    (functor_join_beta_jglue idmap (rot p) true q) (functor_join_beta_jglue idmap (rot p) false q)).
  exact (ap (fun h=>ap_compose (Z p) CDEulerHopfInput.CDEulerHopfInput.read (CDEulerHopfInput.CDEulerHopfInput.arc q) @ ap (ap CDEulerHopfInput.CDEulerHopfInput.read) h @
    CDEulerHopfInput.CDEulerHopfInput.arc_read (rot p q) @ ap merid (CDEulerCoordinates.CDEulerCoordinates.rotation_coordinate p q)) b).
Defined.
End Chart.
End CDNormalizerAxisMarks.
