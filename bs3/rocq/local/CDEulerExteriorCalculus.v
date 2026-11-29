From HoTT Require Import Basics Types Pointed Homotopy.Join.Core.
Require CDJoinedCorrection CDEulerExterior.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDEulerExteriorCalculus.
Module J:=CDJoinedCorrection.CDJoinedCorrection.
Local Notation m:=equiv_p1_1q.
Definition chain {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}(p:x=y)
  {q:f x=f y}{r:g (f x)=g (f y)}(u:ap f p=q)(v:ap g q=r):ap (g o f) p=r :=
  ap_compose f g p @ ap (ap g) u @ v.
Definition nest {X Y Z W:Type}(f:X->Y)(g:Y->Z)(h:Z->W){x y:X}(p:x=y)
  {q:f x=f y}{r:g (f x)=g (f y)}{s:h (g (f x))=h (g (f y))}
  (a:ap f p=q)(b:ap g q=r)(c:ap h r=s):
  chain (g o f) h p (chain f g p a b) c=chain f (h o g) p a (chain g h q b c).
Proof. destruct a,b,c,p. reflexivity. Defined.

Local Definition compose_pair {X Y Z:Type}(u:X->Y)(v:Y->Z){a b c:X}(l:a=c)(r:b=c)
  {p:u a=u c}{q:u b=u c}(i:ap u l=p)(j:ap u r=q)
  {p':v (u a)=v (u c)}{q':v (u b)=v (u c)}(i':ap v p=p')(j':ap v q=q'):
  J.pair_path (v o u) l r @
    ((ap_compose u v l @ (ap (ap v) i @ i')) @@ ap inverse (ap_compose u v r @ (ap (ap v) j @ j'))) =
  (ap_compose u v (l @ r^) @ ap (ap v) (J.pair_path u l r @ (i @@ ap inverse j))) @
    (J.pair_path v p q @ (i' @@ ap inverse j')).
Proof. destruct i,j,i',j',l,r. reflexivity. Defined.
Definition sequential {A B C D E F:Type}(f:A->C)(g:B->D)(h:C->E)(i:D->F)(a a':A)(b:B):
  J.composite_beta f g h i a a' b=
  ap_compose (functor_join f g) (functor_join h i) (zigzag a a' b)
  @ ap (ap (functor_join h i)) (J.normalized_beta f g a a' b) @ J.normalized_beta h i (f a) (f a') (g b).
Proof. exact (compose_pair (functor_join f g) (functor_join h i) (jglue a b) (jglue a' b)
  (functor_join_beta_jglue f g a b) (functor_join_beta_jglue f g a' b)
  (functor_join_beta_jglue h i (f a) (g b)) (functor_join_beta_jglue h i (f a') (g b))). Defined.
Definition post {X Y Z:Type}{f g:X->Y}(v:Y->Z)(h:f==g){x y:X}(p:x=y):
  concat_Ap (fun t=>ap v (h t)) p=
    whiskerR (ap_compose f v p) (ap v (h y)) @ (ap_pp v (ap f p) (h y))^ @
    ap (ap v) (concat_Ap h p) @ ap_pp v (h x) (ap g p) @ whiskerL (ap v (h x)) (ap_compose g v p)^.
Proof.
  destruct p. cbn [ap_compose ap concat_Ap]. generalize (h x). generalize (g x). intros z u.
  destruct u. reflexivity.
Defined.
Definition post_flat {X Y:Type}(v:X->Y){x y:X}{p q:x=y}
  {p' q':v x=v y}(a:p'=ap v p)(b:q'=ap v q)(u:p=q):
  whiskerR a 1 @ (ap_pp v p 1)^ @ ap (ap v) (m u) @ ap_pp v 1 q @ whiskerL 1 b^=
    m (a @ ap (ap v) u @ b^).
Proof.
  revert p' a. refine (paths_ind_r _ _ _). revert q' b. refine (paths_ind_r _ _ _).
  destruct u,p. reflexivity.
Defined.
Definition pre {X Y Z:Type}{f g:Y->Z}(v:X->Y)(h:f==g){x y:X}(p:x=y):
  concat_Ap (fun t=>h (v t)) p=whiskerR (ap_compose v f p) (h (v y)) @
    concat_Ap h (ap v p) @ whiskerL (h (v x)) (ap_compose v g p)^.
Proof.
  destruct p. cbn [ap_compose ap concat_Ap]. generalize (h (v x)). generalize (g (v x)).
  intros z u. destruct u. reflexivity.
Defined.
Definition pre_flat {Z:Type}{x y:Z}{p p' q q':x=y}(a:p=p')(b:q=q')(u:p'=q'):
  whiskerR a 1 @ m u @ whiskerL 1 b^=m (a @ u @ b^).
Proof. destruct a,b,u,p. reflexivity. Defined.
Definition change_path {X Y:Type}{f g:X->Y}(h:f==g){x y:X}{p q:x=y}(e:p=q):
  concat_Ap h p=whiskerR (ap (ap f) e) (h y) @ concat_Ap h q @ whiskerL (h x) (ap (ap g) e)^.
Proof. destruct e. cbn. hott_simpl. Defined.
Local Definition ap_angular {X Y I M:Type}(v:X->Y){x y:X}(l:I->x=y){t t':I}(s:t=t')
  (w:I->M)(r:M->v x=v y)(h:forall t,ap v (l t)=r (w t)):
  ap (ap v) (ap l s) @ h t'=h t @ ap r (ap w s).
Proof. destruct s. exact (concat_1p _ @ (concat_p1 _)^). Defined.
Definition post_angle {X Y I M:Type}(v:X->Y){x y:X}(l:I->x=y){t t':I}(s:t=t')
  (w:I->M)(r:M->v x=v y)(h:forall t,ap v (l t)=r (w t))
  {p q:x=y}(u:p=l t)(z:q=l t'){p' q':v x=v y}(a:p'=ap v p)(b:q'=ap v q):
  a @ ap (ap v) (u @ ap l s @ z^) @ b^=
  (a @ ap (ap v) u @ h t) @ ap r (ap w s) @ (b @ ap (ap v) z @ h t')^.
Proof.
  revert p' a. refine (paths_ind_r _ _ _). revert q' b. refine (paths_ind_r _ _ _).
  destruct s. revert p u. refine (paths_ind_r _ _ _). revert q z. refine (paths_ind_r _ _ _).
  cbn. hott_simpl.
Defined.
Definition inner_angle {X}{x y:X}{p q r s t u:x=y}
  (a:p=q)(b:q=r)(h:r=s)(b':u=s)(a':t=u):
  (a @ (b @ h @ b'^) @ a'^)= (a @ b) @ h @ (a' @ b')^.
Proof. destruct a,b,h,b',a'. hott_simpl. Defined.
Local Notation flag:=CDEulerExterior.CDEulerExterior.flagged.
Definition pre_flag {Z:Type}{x y:Z}{n:x=x}{s:y=y}(e:n=1)(d:s=1)
  {p p' q q':x=y}(a:p=p')(b:q=q')(u:p'=q'):
  whiskerR a s @ flag e d u @ whiskerL n b^=flag e d (a @ u @ b^).
Proof.
  revert n e. refine (paths_ind_r _ _ _). revert s d. refine (paths_ind_r _ _ _).
  destruct a,b,u,p. reflexivity.
Defined.
Definition pre_angle {X}{x y:X}{p q r s t u v w:x=y}
  (a:p=q)(b:q=r)(c:r=s)(k:s=t)(c':u=t)(b':v=u)(a':w=v):
  a @ (b @ (c @ k @ c'^) @ b'^) @ a'^ = (a @ b @ c) @ k @ (a' @ b' @ c')^.
Proof. destruct a,b,c,k,c',b',a'. reflexivity. Defined.
Definition post_disk {X Y I M:Type}(v:X->Y){x y:X}(l:I->x=y){t t':I}(s:t=t')
  (w:I->M)(r:M->v x=v y)(h:forall t,ap v (l t)=r (w t))
  {p q:x=y}(u:p=l t)(z:q=l t'){p' q':v x=v y}(a:p'=ap v p)(b:q'=ap v q)
  (H:p @ 1=1 @ q)(E:H=m (u @ ap l s @ z^)):
  whiskerR a 1 @ (ap_pp v p 1)^ @ ap (ap v) H @ ap_pp v 1 q @ whiskerL 1 b^=
    m ((a @ ap (ap v) u @ h t) @ ap r (ap w s) @ (b @ ap (ap v) z @ h t')^).
Proof. destruct E^. exact (post_flat v a b _ @ ap m (post_angle v l s w r h u z a b)). Defined.
End CDEulerExteriorCalculus.
