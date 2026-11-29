From HoTT Require Import Basics Types Pointed Homotopy.Join.Core.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDJoinedCorrection.
Local Definition over_pair {X Y:Type}{f g:X->Y}{x y:X}(p:x=y){u:f x=g x}{v:f y=g y}
  (k:ap f p @ v=u @ ap g p):transport (fun z=>f z=g z) p u=v.
Proof. transport_paths FlFr. exact k. Defined.
Local Definition read_pair {X Y:Type}{f g:X->Y}(h:f==g){x y:X}(p:x=y)
  (k:ap f p @ h y=h x @ ap g p)(j:apD h p=over_pair p k):
  concat_Ap h p=k.
Proof.
  destruct p. cbn [apD ap over_pair transport] in j. cbn [concat_Ap ap] in k |- *.
  unfold over_pair in j. cbn in j.
  generalize dependent k. generalize (h x).
  generalize (g x). intros v u. destruct u. intro k.
  cbn. hott_simpl. unfold moveR_Vp. cbn. hott_simpl.
  intro j. exact (ap inverse j @ inv_V k).
Defined.
Definition beta_pair {A B Y:Type}(f g:Join A B->Y)
  (l:forall a,f (joinl a)=g (joinl a))(r:forall b,f (joinr b)=g (joinr b))
  (k:forall a b,ap f (jglue a b) @ r b=l a @ ap g (jglue a b))(a:A)(b:B):
  concat_Ap (Join_ind_FlFr f g l r k) (jglue a b)=k a b :=
  read_pair _ _ _ (Join_ind_beta_jglue _ _ _ _ a b).
Local Definition over_composite {X Y Z:Type} (f:X->Y)(g:Y->Z)(t:X->Z)
  {x y:X}(p:x=y){u:t x=g (f x)}{v:t y=g (f y)}
  (k:ap t p @ v=u @ ap g (ap f p)):transport (fun z=>t z=g (f z)) p u=v.
Proof. transport_paths FlFFr. exact k. Defined.
Local Definition read_composite {X Y Z:Type} (f:X->Y)(g:Y->Z)(t:X->Z)
  (h:t==g o f){x y:X}(p:x=y)(k:ap t p @ h y=h x @ ap g (ap f p))
  (j:apD h p=over_composite f g t p k):
  concat_Ap h p @ whiskerL (h x) (ap_compose f g p)=k.
Proof.
  destruct p. cbn [apD] in j. unfold over_composite in j. cbn in j.
  cbn [concat_Ap ap ap_compose] in k |- *. generalize dependent k. generalize (h x).
  generalize (g (f x)). intros v u. destruct u. intro k.
  cbn. hott_simpl. unfold moveR_Vp. cbn. hott_simpl.
  intro j. exact (ap inverse j @ inv_V k).
Defined.
Definition beta_composite {A B Y Z:Type}(f:Join A B->Y)(g:Y->Z)(t:Join A B->Z)
  (l:forall a,t (joinl a)=g (f (joinl a)))(r:forall b,t (joinr b)=g (f (joinr b)))
  (k:forall a b,ap t (jglue a b) @ r b=l a @ ap g (ap f (jglue a b)))(a:A)(b:B):
  concat_Ap (Join_ind_FlFFr f g t l r k) (jglue a b) @ whiskerL (l a) (ap_compose f g (jglue a b))=k a b :=
  read_composite f g t _ _ _ (Join_ind_beta_jglue _ _ _ _ a b).

Section Compose.
Context {A B C D E F:Type}(f:A->C)(g:B->D)(h:C->E)(i:D->F).
Let u:=functor_join f g. Let v:=functor_join h i.
Let w:=functor_join (h o f) (i o g).
Definition fuse_glue (a:A)(b:B):
  concat_Ap (functor_join_compose f g h i) (jglue a b) @
    whiskerL 1 (ap_compose u v (jglue a b)) =
  equiv_p1_1q (functor_join_beta_jglue (h o f) (i o g) a b @
    (ap (ap v) (functor_join_beta_jglue f g a b) @ functor_join_beta_jglue h i (f a) (g b))^).
Proof.
  unfold functor_join_compose. refine (beta_composite u v w _ _ _ a b @ _).
  reflexivity.
Defined.
End Compose.
Section Change.
Context {A B C D:Type}{f f':A->C}{g g':B->D}(h:f==f')(k:g==g').
Definition change_glue (a:A)(b:B):
  concat_Ap (functor2_join h k) (jglue a b)=
    (functor_join_beta_jglue f g a b @@ 1) @
      ((1 @@ functor_join_beta_jglue f' g' a b) @ join_natsq (h a) (k b))^.
Proof.
  unfold functor2_join. refine (beta_pair _ _ _ _ _ a b @ _). reflexivity.
Defined.
End Change.
Definition arc_beta {A B C D:Type}(f:A->C)(g:B->D)(a a':A)(b:B):
  ap (functor_join f g) (zigzag a a' b)=zigzag (f a) (f a') (g b).
Proof.
  unfold zigzag. exact (ap_pp _ _ _ @
    (functor_join_beta_jglue f g a b @@ (ap_V _ _ @ ap inverse (functor_join_beta_jglue f g a' b)))).
Defined.
Definition across {X:Type}{x x' y y' z z':X}
  {l:x=z}{l':x'=z'}{r:y=z}{r':y'=z'}{n:x=x'}{s:y=y'}{m:z=z'}
  (a:l @ m = n @ l')(b:r @ m = s @ r'):(l @ r^) @ s = n @ (l' @ r'^).
Proof.
  destruct n,s,m.
  exact (equiv_p1_1q (ap011 (fun i j=>i @ j^)
    (equiv_p1_1q^-1 a) (equiv_p1_1q^-1 b))).
Defined.
Definition pair_path {X Y:Type}(f:X->Y){x y z:X}(l:x=z)(r:y=z):
  ap f (l@r^)=ap f l @ (ap f r)^ := ap_pp f l r^ @ whiskerL (ap f l) (ap_V f r).
Definition across_path {X Y:Type}{f g:X->Y}(h:f==g){x y z:X}(l:x=z)(r:y=z):
  concat_Ap h (l@r^)=whiskerR (pair_path f l r) (h y)
     @ across (concat_Ap h l) (concat_Ap h r)
     @ whiskerL (h x) (pair_path g l r)^.
Proof.
  destruct l,r. unfold pair_path. cbn [concat_Ap ap_V ap_pp ap concat inverse whiskerL whiskerR].
  match goal with |- context [h ?v] => generalize (h v); generalize (g v) end.
  intros t e. destruct e. reflexivity.
Defined.
Definition vertical {X Y:Type}{f g t:X->Y}(h:f==g)(k:g==t){x y:X}(p:x=y):
  concat_Ap (fun z=>h z @ k z) p =
  concat_p_pp _ _ _ @ whiskerR (concat_Ap h p) (k y) @ concat_pp_p _ _ _
  @ whiskerL (h x) (concat_Ap k p) @ concat_p_pp _ _ _.
Proof.
  destruct p. cbn [concat_Ap ap]. generalize (k x). generalize (t x).
  generalize (h x). generalize (g x). intros v a w b. destruct a,b. reflexivity.
Defined.
Local Definition angle_cell {A B:Type}(a:A){b b':B}(t:b=b')
  {p:joinl a=joinr b}{p':joinl a=joinr b'}(h:p=jglue a b)(h':p'=jglue a b'):
  p @ ap joinr t=1 @ p' :=
  (h @@ 1) @ ((1 @@ h') @ join_natsq (idpath a) t)^.
Local Definition angular_alg {A B:Type}(a a':A){b b':B}(s:b=b')
  {p:joinl a=joinr b}{q:joinl a'=joinr b}{p':joinl a=joinr b'}{q':joinl a'=joinr b'}
  (i:p=jglue a b)(j:q=jglue a' b)(i':p'=jglue a b')(j':q'=jglue a' b')
  {pr qr:@joinl A B a=joinl a'}(k:pr=p @ q^)(k':qr=p' @ q'^):
  whiskerR k 1 @ across (angle_cell a s i i') (angle_cell a' s j j') @ whiskerL 1 k'^ =
  equiv_p1_1q ((k @ (i @@ ap inverse j)) @ ap (zigzag a a') s @ (k' @ (i' @@ ap inverse j'))^).
Proof.
  destruct s. revert pr k. refine (paths_ind_r _ _ _). revert qr k'. refine (paths_ind_r _ _ _).
  revert p i. refine (paths_ind_r _ _ _). revert q j. refine (paths_ind_r _ _ _).
  revert p' i'. refine (paths_ind_r _ _ _). revert q' j'. refine (paths_ind_r _ _ _).
  unfold angle_cell,across,join_natsq. cbn.
  generalize (jglue a b),(jglue a' b). generalize (@joinl A B a),(@joinl A B a').
  intros x y p q. destruct p,q. reflexivity.
Defined.
Definition normalized_beta {A B C D:Type}(f:A->C)(g:B->D)(a a':A)(b:B):
  ap (functor_join f g) (zigzag a a' b)=zigzag (f a) (f a') (g b):=
  pair_path _ _ _ @ (functor_join_beta_jglue f g a b @@ ap inverse (functor_join_beta_jglue f g a' b)).
Definition angular_change {A B C D:Type}(f:A->C){g g':B->D}(k:g==g')(a a':A)(b:B):
  concat_Ap (functor2_join (fun x=>idpath (f x)) k) (zigzag a a' b)=
    equiv_p1_1q (normalized_beta f g a a' b @ ap (zigzag (f a) (f a')) (k b) @
      (normalized_beta f g' a a' b)^).
Proof.
  unfold zigzag at 1. rewrite across_path,!change_glue. apply angular_alg.
Defined.
Local Definition remove_composition {X:Type}{x y:X}{a b b' t:x=y}
  (j:b=b')(l:a=t)(r:b'=t):
  equiv_p1_1q (l @ r^) @ (whiskerL 1 j)^=equiv_p1_1q (l @ (j @ r)^).
Proof. destruct j,l,r. match goal with p:(_=_) |- _ => destruct p end. reflexivity. Defined.
Local Definition composition_alg {X:Type}{x y z:X}{s:x=z}{t:y=z}
  {p p':x=z}{q q':y=z}
  (i:p=s)(j:q=t)(i':p'=s)(j':q'=t)
  {pr qr:x=y}(k:pr=p @ q^)(k':qr=p' @ q'^):
  whiskerR k 1 @ across (equiv_p1_1q (i @ i'^)) (equiv_p1_1q (j @ j'^)) @ whiskerL 1 k'^ =
  equiv_p1_1q ((k @ (i @@ ap inverse j)) @ (k' @ (i' @@ ap inverse j'))^).
Proof.
  revert pr k. refine (paths_ind_r _ _ _). revert qr k'. refine (paths_ind_r _ _ _).
  revert p i. refine (paths_ind_r _ _ _). revert q j. refine (paths_ind_r _ _ _).
  revert p' i'. refine (paths_ind_r _ _ _). revert q' j'. refine (paths_ind_r _ _ _).
  destruct s,t. reflexivity.
Defined.
Section Composition.
Context {A B C D E F:Type}(f:A->C)(g:B->D)(h:C->E)(i:D->F).
Let u:=functor_join f g. Let v:=functor_join h i. Let t:=functor_join (h o f) (i o g).
Let fus:=functor_join_compose f g h i.
Let edge (x:A)(b:B):ap (v o u) (jglue x b)=jglue (h (f x)) (i (g b)):=
  ap_compose u v _ @ (ap (ap v) (functor_join_beta_jglue f g x b) @ functor_join_beta_jglue h i (f x) (g b)).
Local Definition fuse_plain (x:A)(b:B):concat_Ap fus (jglue x b)=
  equiv_p1_1q (functor_join_beta_jglue (h o f) (i o g) x b @ (edge x b)^).
Proof.
  refine (_ @ remove_composition _ _ _).
  apply moveL_pV. exact (fuse_glue f g h i x b).
Defined.
Definition composite_beta (a a':A)(b:B):
  ap (v o u) (zigzag a a' b)=zigzag (h (f a)) (h (f a')) (i (g b)):=
  pair_path (v o u) _ _ @ (edge a b @@ ap inverse (edge a' b)).
Definition angular_fusion (a a':A)(b:B):
  concat_Ap fus (zigzag a a' b)=
    equiv_p1_1q (normalized_beta (h o f) (i o g) a a' b @ (composite_beta a a' b)^).
Proof.
  unfold zigzag at 1. rewrite across_path,!fuse_plain. apply composition_alg.
Defined.
End Composition.
End CDJoinedCorrection.
