(** Composition of the two pole charts commutes with inversion of a
    marked path. *)
From HoTT Require Import Basics Types.
Require CDCarrierDoubleRead CDCarrierEdgePasting CDNormalizerCarrierMarkings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierFaceInversion.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Local Notation edge:=CDCarrierEdgePasting.CDCarrierEdgePasting.edge.
Local Notation paste:=CDCarrierEdgePasting.CDCarrierEdgePasting.paste.
Local Notation push_inv:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.push_inverse.
Definition align {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}{p q:x=y}(h:p=q)
 {p' q':f x=f y}{p'' q'':g(f x)=g(f y)}
 (l:ap f p=p')(r:ap f q=q')(l':ap g p'=p'')(r':ap g q'=q'')
 (u:ap (g o f) p=p'')(v:ap (g o f) q=q'')(lawL:edge f g l l'=u)(lawR:edge f g r r'=v)
 (h':p'=q')(h'':p''=q'')
 (a:ap (ap f) h @ r=l@h')(b:ap (ap g) h' @ r'=l'@h''):
 ap (ap(g o f)) h @ v=u @ h'':=
 (whiskerL (ap (ap (g o f)) h) lawR)^ @ paste f g h l r l' r' h' h'' a b @ whiskerR lawL h''.
Local Definition singleton {T:Type}(x:T)(P:forall t:x=x,1=1@t->Type)(u:P 1 1):forall t v,P t v.
Proof. refine (@equiv_path_ind _ 1 _ (fun t=>equiv_ap (equiv_concat_l (idpath x) x) (idpath x) t) P _). exact u. Defined.
Section Change.
Context {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}{p q:x=y}(h:p=q)
 {p' q':f x=f y}{p'' q'':g(f x)=g(f y)}
 (l:ap f p=p')(r:ap f q=q')(l':ap g p'=p'')(r':ap g q'=q'')
 (u:ap (g o f) p=p'')(v:ap (g o f) q=q'')(lawL:edge f g l l'=u)(lawR:edge f g r r'=v)
 (h':p'=q')(h'':p''=q'')
 (a:ap (ap f) h @ r=l@h')(b:ap (ap g) h' @ r'=l'@h'')
 (c:ap (ap (g o f)) h @ v = u @ h'')
 (actual:align f g h l r l' r' u v lawL lawR h' h'' a b=c).
Definition inverse_face:
 align f g (ap inverse h) (vmark f l) (vmark f r) (vmark g l') (vmark g r')
   (vmark (g o f) u) (vmark (g o f) v) (vertical_chain f g p l l' @ ap (vmark (g o f)) lawL)
   (vertical_chain f g q r r' @ ap (vmark (g o f)) lawR)
   (ap inverse h') (ap inverse h'') (push_inv f h l r h' a) (push_inv g h' l' r' h'' b)
 = push_inv (g o f) h u v h'' c.
Proof.
 subst c. subst u. subst v. destruct h,l,r,l',r',p.
 revert h' a h'' b. srapply singleton. srapply singleton. reflexivity.
Defined.
End Change.
End CDCarrierFaceInversion.
