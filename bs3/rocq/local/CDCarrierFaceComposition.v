(** Pasting and reversing a common face commute with composition of the two chart readings. *)
From HoTT Require Import Basics Types.
Require CDCarrierFaceInversion CDNormalizerCarrierMarkings CDCarrierEdgePasting.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDCarrierFaceComposition.
Local Notation align:=CDCarrierFaceInversion.CDCarrierFaceInversion.align.
Local Notation sing:=CDCarrierFaceInversion.CDCarrierFaceInversion.singleton.
Local Notation edge:=CDCarrierEdgePasting.CDCarrierEdgePasting.edge.
Local Notation back:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.back.
Local Notation paste:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.paste.

Section Faces.
Context {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}{p q:x=y}(h:p=q)
 {p' q':f x=f y}{p'' q'':g(f x)=g(f y)}
 (l:ap f p=p')(m:ap f q=q')(l':ap g p'=p'')(m':ap g q'=q'')
 (u:ap (g o f) p=p'')(v:ap (g o f) q=q'')
 (lawL:edge f g l l'=u)(lawM:edge f g m m'=v)
 (j:p'=q')(k:p''=q'')
 (a:ap (ap f) h @ m=l@j)(b:ap (ap g) j @ m'=l'@k)
 (c:ap (ap (g o f)) h @ v=u@k)
 (first:align f g h l m l' m' u v lawL lawM j k a b=c).

Definition back_face:
 align f g h^ m l m' l' v u lawM lawL j^ k^
   (back (ap f) h l m j a) (back (ap g) j l' m' k b)
 = back (ap (g o f)) h u v k c.
Proof.
 subst c. subst u. subst v. destruct h,l,m,l',m',p.
 revert j a k b. srapply sing. srapply sing. reflexivity.
Defined.

Context {r:x=y}(h2:q=r){r':f x=f y}{r'':g(f x)=g(f y)}
 (n:ap f r=r')(n':ap g r'=r'')(w:ap (g o f) r=r'')(lawR:edge f g n n'=w)
 (j2:q'=r')(k2:q''=r'')
 (a2:ap (ap f) h2 @ n=m@j2)(b2:ap (ap g) j2 @ n'=m'@k2)
 (c2:ap (ap (g o f)) h2 @ w=v@k2)
 (second:align f g h2 m n m' n' v w lawM lawR j2 k2 a2 b2=c2).

Definition paste_face:
 align f g (h@h2) l n l' n' u w lawL lawR (j@j2) (k@k2)
   (paste (ap f) a a2) (paste (ap g) b b2)
 = paste (ap (g o f)) c c2.
Proof.
 subst c. subst c2. subst u. subst v. subst w. destruct h,h2,l,m,n,l',m',n',p.
 revert j a j2 a2 k b k2 b2. srapply sing. srapply sing. srapply sing. srapply sing. reflexivity.
Defined.
End Faces.
End CDCarrierFaceComposition.
