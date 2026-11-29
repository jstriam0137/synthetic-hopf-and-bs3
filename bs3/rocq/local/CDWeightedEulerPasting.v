Require CDNormalizerCentralRectangle.
From HoTT Require Import Basics Types Pointed Cubical.PathSquare Homotopy.Join
  Homotopy.Suspension Homotopy.HSpaceS1 Spaces.Spheres.
Require CDWeightedEulerMiddle CDExteriorCancellation.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDWeightedEulerPasting.
Import CDWeightedEulerMiddle.CDWeightedEulerMiddle.
Local Notation C:=(Sphere@{Set} 1).
Section Shift.
Context {X:Type}{n s:X}(mer:C->n=s)
  {p:n = n}{q:s = s}{l r:n=s}(ep:p=1)(eq:q=1)
  {a b:C}(lm:l=mer a)(rm:r=mer b)(w:a=b)(z:PathSquare p q l r)
  (angular:sq_GGGG ep eq lm rm z=sq_1G (ap mer w)).
Definition shift_end {t:C}(h:b=t)(mark:r=mer t)(v:mark=rm @ ap mer h):
  sq_GGGG ep eq lm mark z=sq_1G (ap mer (w@h)).
Proof. destruct h. rewrite v,concat_p1,concat_p1. exact angular. Defined.
Definition shift_start {t:C}(h:a=t)(mark:l=mer t)(v:mark=lm @ ap mer h):
  sq_GGGG ep eq mark rm z=sq_1G (ap mer (h^@w)).
Proof. destruct h. rewrite v,concat_p1,concat_1p. exact angular. Defined.
End Shift.

Section Flatten.
Context {X:Type}{w x y z:X}{p p' p'':w=x}{q q' q'':y=z}{r r' r'':w=y}{s s' s'':x=z}.
Definition flatten (a:p=p')(b:q=q')(c:r=r')(d:s=s')
  (a':p'=p'')(b':q'=q'')(c':r'=r'')(d':s'=s'')(v:PathSquare p q r s):
  sq_GGGG (a@a') (b@b') (c@c') (d@d') v=sq_GGGG a' b' c' d' (sq_GGGG a b c d v).
Proof. destruct a,b,c,d,a',b',c',d'. reflexivity. Defined.
End Flatten.

Definition marked_center `{Univalence} (a b c d:C):=ltac:(
  let v:=constr:(center a b c d) in
  let z:=eval cbv beta iota zeta delta [center pr2 CDNormalizerCentralRectangle.CDNormalizerCentralRectangle.marked_rectangle] in (v.2) in
  lazymatch z with @equiv_fun _ _ (?f2 ?a2 ?b2 ?c2 ?d2)
    (@equiv_fun _ _ (?f1 ?a1 ?b1 ?c1 ?d1) (@equiv_fun _ _ (?f0 ?a0 ?b0 ?c0 ?d0) ?sq)) =>
    let inner:=constr:(flatten a0 b0 c0 d0 a1 b1 c1 d1 sq) in
    let proof:=constr:(flatten (a0@a1) (b0@b1) (c0@c1) (d0@d1) a2 b2 c2 d2 sq @
      ap (sq_GGGG a2 b2 c2 d2) inner) in
    exact proof end).
End CDWeightedEulerPasting.
