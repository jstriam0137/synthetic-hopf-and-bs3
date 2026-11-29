(** At a pole the last index transports are reflexive.  Express the
    angular comparison there by a change of all four marks at once. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDNormalizerSquareInterchange CDNormalizerAngularRebase.
Local Open Scope path_scope.
Module CDNormalizerAngularSlide.
Import CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.
Local Notation image:=CDNormalizerAngularRebase.CDNormalizerAngularRebase.image.
Definition marks {A B C D:Type}{a a':A}{b b':B}{c c':C}{d d':D}
  (i:a=a')(j:b=b')(k:c=c')(m:d=d'):
  ((a,b),(c,d))=((a',b'),(c',d')):=path_prod' (path_prod' i j) (path_prod' k m).
Local Definition just_unit {T:Type}(x:T)
  (P:forall s:x=x,1@s=1->Type)(k:P 1 1):forall s t,P s t.
Proof.
  refine (@equiv_path_ind _ 1 _ (fun s=>equiv_path_inverse _ _ oE equiv_ap (equiv_concat_l (idpath x) x) (idpath x) s) P _).
  exact k.
Defined.
Section Cell.
Context {X Y:Type}(f:X->Y){w x y z:X}
  {a a':w=x}{b b':y=z}{c:w=y}{d d':x=z}
  {a0 a1:f w=f x}{b0 b1:f y=f z}{c0:f w=f y}{d0 d2:f x=f z}
  (u:a=a')(v:b=b')(t:d=d')
  (i:ap f a'=a1)(j:ap f b'=b1)(k:ap f c=c0)(m:ap f d'=d2)
  (l:ap f a=a0)(r:ap f b=b0)(s:ap f d=d0)(q:d0=d2)
  (n:a0=a1)(bt:b0=b1)
  (hi:ap (ap f) u @ i=l@n)(hj:ap (ap f) v @ j=r@bt)
  (hm:ap (ap f) t @ m=((s@1)@q)@1).
Let src:=edges a b c d. Let src':=edges a' b' c d'.
Let dst:=edges a0 b0 c0 d0. Let dst':=edges a1 b1 c0 d2.
Let shift:frame src src':=((u,v),(1,t)).
Let target:frame dst dst':=((n,bt),(1,q)).
Let unmarked:frame (boundary_map f src) dst:=((l,r),(k,s)).
Let marked:frame (boundary_map f src') dst':=((i,j),(k,m)).
Definition components:face f shift target unmarked marked:=
  marks hi hj (concat_1p k @ (concat_p1 k)^)
    (hm @ (concat_p1 _ @ whiskerR (concat_p1 s) q)).
Definition as_slide (cell:PathSquare a b c d)(out:PathSquare a0 b0 c0 d0)
  (g:sq_GGGG l r k s (sq_ap f cell)=out):
  image f u v t i j k m l r s 1 q 1 n bt hi hj hm cell out g=
    slide f shift target unmarked marked components cell @ ap (rebase target) g.
Proof.
  cbv beta zeta delta [components src src' dst dst' shift target unmarked marked].
  clear marked unmarked target shift src src' dst dst'.
  destruct g,u,v,t,l,r,k,s,n,bt,q.
  revert i hi j hj m hm. srapply just_unit. srapply just_unit. srapply just_unit.
  destruct cell. reflexivity.
Defined.
End Cell.
End CDNormalizerAngularSlide.
