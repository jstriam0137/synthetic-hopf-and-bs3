From HoTT Require Import Basics Types Cubical.PathSquare.
Local Open Scope path_scope.
Module CDNormalizerAngularRebase.
Local Definition flatten {S:Type}{w' x' y' z':S}{a a' a'':w'=x'}{b b' b'':y'=z'}
  {c c' c'':w'=y'}{d d' d'':x'=z'}(a1:a=a')(b1:b=b')(c1:c=c')(d1:d=d')
  (a2:a'=a'')(b2:b'=b'')(c2:c'=c'')(d2:d'=d'')(g:PathSquare a b c d):
  sq_GGGG a2 b2 c2 d2 (sq_GGGG a1 b1 c1 d1 g)=sq_GGGG (a1@a2) (b1@b2) (c1@c2) (d1@d2) g.
Proof. destruct a1,b1,c1,d1,a2,b2,c2,d2. reflexivity. Defined.
Section Cell.
Context {X Y:Type}(f:X->Y){w x y z:X}
  {a a':w=x}{b b':y=z}{c:w=y}{d d':x=z}
  {a0 a1:f w=f x}{b0 b1:f y=f z}{c0:f w=f y}{d0 d1 d2 d3:f x=f z}
  (u:a=a')(v:b=b')(t:d=d')
  (i:ap f a'=a1)(j:ap f b'=b1)(k:ap f c=c0)(m:ap f d'=d3)
  (l:ap f a=a0)(r:ap f b=b0)(s:ap f d=d0)(p:d0=d1)(q:d1=d2)(last:d2=d3)
  (n:a0=a1)(bott:b0=b1)
  (hi:ap (ap f) u @ i=l@n)(hj:ap (ap f) v @ j=r@bott)(hm:ap (ap f) t @ m=((s@p)@q)@last).
Local Definition map_rebase (cell:PathSquare a b c d):
  sq_ap f (sq_GGGG u v 1 t cell)=sq_GGGG (ap (ap f) u) (ap (ap f) v) 1 (ap (ap f) t) (sq_ap f cell).
Proof. destruct u,v,t. reflexivity. Defined.
Definition image (cell:PathSquare a b c d)(read:PathSquare a0 b0 c0 d1)
  (g:sq_GGGG 1 1 1 p (sq_GGGG l r k s (sq_ap f cell))=read):
  sq_GGGG i j k m (sq_ap f (sq_GGGG u v 1 t cell))=sq_GGGG 1 1 1 last (sq_GGGG n bott 1 q read).
Proof.
  rewrite <-g. rewrite map_rebase. rewrite !flatten. rewrite hi,hj,hm.
  rewrite !concat_p1,!concat_1p,!concat_pp_p. reflexivity.
Defined.
End Cell.
End CDNormalizerAngularRebase.

