From HoTT Require Import Basics Types.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierEdgePasting.
Definition edge {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}{p:x=y}
 {p':f x=f y}{p'':g(f x)=g(f y)}(u:ap f p=p')(v:ap g p'=p''):ap (g o f) p=p'':=
 ap_compose f g p @ ap (ap g) u @ v.
Definition paste {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}{p q:x=y}(h:p=q)
 {p' q':f x=f y}{p'' q'':g(f x)=g(f y)}
 (l:ap f p=p')(r:ap f q=q')(l':ap g p'=p'')(r':ap g q'=q'')(h':p'=q')(h'':p''=q'')
 (a:ap (ap f) h @ r=l@h')(b:ap (ap g) h' @ r'=l'@h''):
 ap (ap(g o f)) h @ edge f g r r'=edge f g l l' @ h''.
Proof.
 destruct h,l,r,l',r'. cbn [ap] in a,b. rewrite !concat_1p in a.
 rewrite <-a in b. cbn [ap] in b. rewrite !concat_1p in b.
 rewrite <-b. rewrite concat_1p,concat_p1. reflexivity.
Defined.
Definition fixed {X:Type}{x y:X}(p:x=y):(p@1)@p^=1.
Proof. hott_simpl. Defined.
End CDCarrierEdgePasting.
