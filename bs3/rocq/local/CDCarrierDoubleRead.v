From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDCarrierColumnInduction CDNormalizerColumnSquare.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierDoubleRead.
Import CDCarrierColumnInduction.CDCarrierColumnInduction.
Local Definition flatten {X:Type}{w x y z:X}{p p' p'':w=x}{q q' q'':y=z}{r r' r'':w=y}{s s' s'':x=z}
 (a:p=p')(b:q=q')(c:r=r')(d:s=s')(a':p'=p'')(b':q'=q'')(c':r'=r'')(d':s'=s'')(v:PathSquare p q r s):
 sq_GGGG (a@a') (b@b') (c@c') (d@d') v=sq_GGGG a' b' c' d' (sq_GGGG a b c d v).
Proof. destruct a,b,c,d,a',b',c',d'. reflexivity. Defined.
Record shape (A T:Type):={s0:A->T;s1:A->T;sy:T;sz:T;sl:forall a,s0 a=s1 a;sp:forall a,s0 a=sy;sq:forall a,s1 a=sz}.
Arguments Build_shape {A T}.
Arguments s0 {A T} _ _. Arguments s1 {A T} _ _. Arguments sy {A T} _. Arguments sz {A T} _.
Arguments sl {A T} _ _. Arguments sp {A T} _ _. Arguments sq {A T} _ _.
Definition col {A T}(s:shape A T):=C.column (sl s) (sp s) (sq s).
Definition observation {A T}(s:shape A T)(a b:A):=
 PathSquare (sl s a)^ (sl s b)^ (sq s a @ (sq s b)^) (sp s a @ (sp s b)^).
Definition observe {A T}(s:shape A T)(a b:A)(v:col s):observation s a b:=R.reverse (S.read v a b).
Record chart {A T V:Type}(s:shape A T)(f:T->V):={
 edgeL:forall a,f(s0 s a)=f(s1 s a);edgeP:forall a,f(s0 s a)=f(sy s);edgeQ:forall a,f(s1 s a)=f(sz s);
 betaL:forall a,ap f (sl s a)=edgeL a;betaP:forall a,ap f (sp s a)=edgeP a;betaQ:forall a,ap f (sq s a)=edgeQ a}.
Arguments Build_chart {A T V} _ _.
Arguments edgeL {A T V s f} _ _. Arguments edgeP {A T V s f} _ _. Arguments edgeQ {A T V s f} _ _.
Arguments betaL {A T V s f} _ _. Arguments betaP {A T V s f} _ _. Arguments betaQ {A T V s f} _ _.
Definition identity {A T V:Type}(s:shape A T)(f:T->V):chart s f:=Build_chart s f
 (fun a=>ap f (sl s a)) (fun a=>ap f (sp s a)) (fun a=>ap f (sq s a)) (fun _=>1)(fun _=>1)(fun _=>1).
Definition contract_chart `{Funext}{A T V:Type}(s:shape A T)(f:T->V)(P:chart s f->Type)(k:P (identity s f)):
 forall a,P a.
Proof. intros [l p q hl hp hq]. revert l hl p hp q hq.
 refine (elim_right _ _ _). refine (elim_right _ _ _). refine (elim_right _ _ _). exact k. Defined.
Definition target {A T V:Type}{s:shape A T}{f:T->V}(c:chart s f):shape A V:=
 Build_shape (f o s0 s) (f o s1 s) (f(sy s)) (f(sz s)) (edgeL c) (edgeP c) (edgeQ c).
Definition mapped {A T V:Type}{s:shape A T}{f:T->V}(c:chart s f):col s->col (target c):=
 C.mapped f (betaL c) (betaP c) (betaQ c).
Definition fused {A T V W:Type}{s:shape A T}{f:T->V}{g:V->W}(c:chart s f)(d:chart (target c) g):chart s (g o f):=
 Build_chart s (g o f) (edgeL d) (edgeP d) (edgeQ d) (fun a=>C.chain f g (betaL c a) (betaL d a))
 (fun a=>C.chain f g (betaP c a) (betaP d a)) (fun a=>C.chain f g (betaQ c a) (betaQ d a)).
Definition composite `{Funext}{A T V W:Type}{s:shape A T}{f:T->V}{g:V->W}(c:chart s f)(d:chart (target c) g)
 (v:col s):mapped d (mapped c v)=mapped (fused c d) v:=
 C.compose f g (betaL c) (betaP c) (betaQ c) (betaL d) (betaP d) (betaQ d) v.
Definition pair {X Y:Type}(f:X->Y){x y z:X}{p:x=z}{q:y=z}{p':f x=f z}{q':f y=f z}
 (e:ap f p=p')(d:ap f q=q'):ap f (p@q^)=p'@q'^:=
 S.J.pair_path f p q @ ap011 (fun u v=>u@v^) e d.
Definition vmark {X Y:Type}(f:X->Y){x y:X}{p:x=y}{r:f x=f y}(e:ap f p=r):ap f p^=r^:=
 ap_V f p @ ap inverse e.
Definition push {A T V:Type}{s:shape A T}{f:T->V}(c:chart s f)(a b:A)(z:observation s a b):observation (target c) a b:=
 sq_GGGG (vmark f (betaL c a)) (vmark f (betaL c b))
 (pair f (betaQ c a) (betaQ c b)) (pair f (betaP c a) (betaP c b)) (sq_ap f z).
Definition reads {A T V:Type}{s:shape A T}{f:T->V}(c:chart s f)(a b:A)(d:col s):
 push c a b (observe s a b d)=observe (target c) a b (mapped c d).
Proof. unfold push,observe,mapped.
 refine (_ @ ap R.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.cell f (d.2 a) (d.2 b) (betaL c a) (betaL c b)
  (betaP c a) (betaQ c a) (betaP c b) (betaQ c b))).
 refine (_ @ (R.reverse_marks _ _ _ _ _)^).
 refine (_ @ ap (sq_GGGG _ _ _ _) (R.reverse_map f (S.read d a b))).
 refine (_ @ flatten _ _ 1 1 _ _ _ _ _). rewrite !concat_1p. reflexivity.
Defined.
Definition vertical_chain {T V W:Type}(f:T->V)(g:V->W){x y:T}(p:x=y){u:f x=f y}{u':g(f x)=g(f y)}
 (a:ap f p=u)(b:ap g u=u'):
 C.chain f g (vmark f a) (vmark g b)=vmark (g o f) (C.chain f g a b).
Proof. destruct a,b,p. reflexivity. Defined.
Definition pair_chain {T V W:Type}(f:T->V)(g:V->W){x y z:T}(p:x=z)(q:y=z)
 {p0:f x=f z}{q0:f y=f z}{p1:g(f x)=g(f z)}{q1:g(f y)=g(f z)}
 (a:ap f p=p0)(b:ap f q=q0)(c:ap g p0=p1)(d:ap g q0=q1):
 C.chain f g (pair f a b) (pair g c d)=pair (g o f) (C.chain f g a c) (C.chain f g b d).
Proof. destruct a,b,c,d,p. revert y q. refine (paths_ind_r _ _ _). reflexivity. Defined.
Definition square_chain {T V W:Type}(f:T->V)(g:V->W){a b c d:T}{l:a=b}{r:c=d}{p:a=c}{q:b=d}
 {l' r' p' q' l'' r'' p'' q''}(bl:ap f l=l')(br:ap f r=r')(bp:ap f p=p')(bq:ap f q=q')
 (cl:ap g l'=l'')(cr:ap g r'=r'')(cp:ap g p'=p'')(cq:ap g q'=q'')
 (w:PathSquare l r p q):
 sq_GGGG cl cr cp cq (sq_ap g (sq_GGGG bl br bp bq (sq_ap f w)))=
 sq_GGGG (C.chain f g bl cl) (C.chain f g br cr) (C.chain f g bp cp) (C.chain f g bq cq) (sq_ap (g o f) w).
Proof. destruct bl,br,bp,bq,cl,cr,cp,cq,w. reflexivity. Defined.
Definition equivalent {A T V W:Type}{s:shape A T}{f:T->V}{g:V->W}
 (c:chart s f)(d:chart (target c) g)(a b:A)(w:observation s a b):
 push d a b (push c a b w)=push (fused c d) a b w.
Proof. unfold push. refine (square_chain f g _ _ _ _ _ _ _ _ w @ _).
 rewrite (vertical_chain f g (sl s a) (betaL c a) (betaL d a)),
 (vertical_chain f g (sl s b) (betaL c b) (betaL d b)),
 (pair_chain f g (sq s a) (sq s b) (betaQ c a) (betaQ c b) (betaQ d a) (betaQ d b)),
 (pair_chain f g (sp s a) (sp s b) (betaP c a) (betaP c b) (betaP d a) (betaP d b)). reflexivity.
Defined.
Definition flat {A T:Type}(y:T):shape A T:=Build_shape (fun _=>y)(fun _=>y) y y (fun _=>1)(fun _=>1)(fun _=>1).
Definition vertex {A T:Type}(y:T):col (@flat A T y):=(1;fun _=>1).
Definition col_ind `{Funext} {A T:Type}(P:forall s:shape A T,col s->Type)(v:forall t,P (flat t) (vertex t)):
 forall s c,P s c.
Proof. intros [x0 x1 y z l p q]. exact (universal_column A T y
 (fun a b z' l' p' q' d=>P (Build_shape a b y z' l' p' q') d) (v y) x0 x1 z l p q).
Defined.
Definition at_flat `{Funext}{A T V W:Type}(f:T->V)(g:V->W)(y:T):
 composite (identity (@flat A T y) f) (identity (target (identity (flat y) f)) g) (vertex y)=1.
Proof.
 unfold composite,C.compose,C.column_path. cbn.
 rewrite path_forall_1. reflexivity.
Defined.
Definition coherent `{Funext}{A T V W:Type}(f:T->V)(g:V->W)(s:shape A T)(v:col s)
 (c:chart s f)(d:chart (target c) g)(a b:A):
 (ap (push d a b) (reads c a b v) @ reads d a b (mapped c v)) @
 ap (observe (target d) a b) (composite c d v)=equivalent c d a b (observe s a b v) @ reads (fused c d) a b v.
Proof.
 revert s v c d a b. srapply col_ind. intro t. srapply contract_chart. srapply contract_chart. intros a b.
 rewrite at_flat. reflexivity.
Defined.
End CDCarrierDoubleRead.
