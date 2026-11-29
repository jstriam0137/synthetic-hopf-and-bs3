(** Pasting the changes of boundary markings with the computation
    of the equatorial column. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Local Open Scope path_scope.
Module CDNormalizerAngularComposition.
Section Cube.
Context {X Y Z X' Y' Z':Type}(f:X->Y)(g:Y->Z)(h:X->Z)
  (f':X'->Y')(g':Y'->Z')(h':X'->Z')(u:X->X')(v:Y->Y')(w:Z->Z')
  (c:forall x,g(f x)=h x)(c':forall x,g'(f' x)=h' x)
  (a:forall x,f'(u x)=v(f x))(b:forall y,g'(v y)=w(g y))
  (d:forall x,h'(u x)=w(h x)).
Definition paste {x:X}{y:Y}{z:Z}(s:f x=y)(t:g y=z)(r:h x=z)
  (motion:ap g s @ t=c x @ r)
  (marks:(ap g' (a x) @ b (f x)) @ ap w (c x)=c' (u x) @ d x):
  ap g' (a x @ ap v s) @ (b y @ ap w t)=c' (u x) @ (d x @ ap w r).
Proof.
  destruct s,t. cbn [ap] in *. rewrite !concat_p1.
  assert (eq:r=(c x)^).
  { apply moveL_V1. exact motion^. }
  rewrite eq,ap_V. refine (_ @ concat_pp_p _ _ _). apply moveL_pV. exact marks.
Defined.
End Cube.
End CDNormalizerAngularComposition.
