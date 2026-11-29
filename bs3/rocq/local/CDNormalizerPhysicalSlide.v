(** Remove the terminal identity path from a physical cone reading
    while preserving the complete equality of marked squares. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDNormalizerAngularSlide CDNormalizerUnitFaces.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerPhysicalSlide.
Module I:=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.
Module A:=CDNormalizerAngularSlide.CDNormalizerAngularSlide.
Module U:=CDNormalizerUnitFaces.CDNormalizerUnitFaces.
Local Notation read0:=CDNormalizerAngularRebase.CDNormalizerAngularRebase.image.
Section Change.
Context {X Y:Type}(f:X->Y){w x y z:X}
  {a a':w=x}{b b':y=z}{c:w=y}{d d':x=z}
  {a0 a1:f w=f x}{b0 b1:f y=f z}{c0:f w=f y}{d0 d2:f x=f z}
  (u:a=a')(v:b=b')(t t':d=d')(back:t'=t)
  (i:ap f a'=a1)(j:ap f b'=b1)(k:ap f c=c0)(m:ap f d'=d2)
  (l:ap f a=a0)(r:ap f b=b0)(s:ap f d=d0)(q:d0=d2)
  (n:a0=a1)(bt:b0=b1)
  (hi:ap (ap f) u @ i=l@n)(hj:ap (ap f) v @ j=r@bt)
  (hm:ap (ap f) t' @ m=((s@1)@q)@1)(rim:ap (ap f) t @ m=s@q)
  (fixed:hm @ U.trim s q=ap (fun d=>ap (ap f) d @m) back @ rim).
Let src:=I.edges a b c d. Let mid:=I.edges a' b' c d'.
Let pure:I.frame src mid:=((u,v),(1,t)).
Let y0:=I.edges a0 b0 c0 d0. Let y1:=I.edges a1 b1 c0 d2.
Let target:I.frame y0 y1:=((n,bt),(1,q)).
Let raw:I.frame (I.boundary_map f src) y0:=((l,r),(k,s)).
Let marked:I.frame (I.boundary_map f mid) y1:=((i,j),(k,m)).
Definition from_physical (cell:PathSquare a b c d)(out:PathSquare a0 b0 c0 d0)
  (g:sq_GGGG l r k s (sq_ap f cell)=out):
  ap (I.read f marked) (ap (fun h=>sq_GGGG u v 1 h cell) back^) @
    read0 f u v t' i j k m l r s 1 q 1 n bt hi hj hm cell out g=
    I.slide f pure target raw marked (A.marks hi hj (U.idle k) rim) cell @ ap (I.rebase target) g.
Proof.
  rewrite A.as_slide. unfold A.components. unfold U.trim in fixed.
  rewrite fixed. destruct back. cbn [ap inverse]. rewrite concat_1p. rewrite (concat_1p rim). reflexivity.
Defined.
End Change.
End CDNormalizerPhysicalSlide.
