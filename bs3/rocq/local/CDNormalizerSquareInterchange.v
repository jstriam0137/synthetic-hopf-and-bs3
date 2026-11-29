(** The four boundary paths of a square vary together.  Changing their
    markings commutes with reading the square through a pair of maps. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerSquareInterchange.
Record boundary {T:Type}(a b c d:T):=
  edges {top:a=b; bottom:c=d; left:a=c; right:b=d}.
Arguments edges {T a b c d}.
Arguments top {T a b c d} _.
Arguments bottom {T a b c d} _.
Arguments left {T a b c d} _.
Arguments right {T a b c d} _.
Definition fill {T:Type}{a b c d:T}(s:boundary a b c d):=
  PathSquare (top s) (bottom s) (left s) (right s).
Definition frame {T:Type}{a b c d:T}(s t:boundary a b c d):=
  (((top s=top t)*(bottom s=bottom t))*((left s=left t)*(right s=right t)))%type.
Definition unit {T:Type}{a b c d:T}(s:boundary a b c d):frame s s:=((1,1),(1,1)).
Definition rebase {T:Type}{a b c d:T}{s t:boundary a b c d}(p:frame s t)(z:fill s):fill t:=
  sq_GGGG (fst (fst p)) (snd (fst p)) (fst (snd p)) (snd (snd p)) z.
Definition frame_ind {T:Type}{a b c d:T}(s:boundary a b c d)
  (P:forall t:boundary a b c d,frame s t->Type)(k:P s (unit s)):
  forall t p,P t p.
Proof. destruct s. intros [x y z w] [[i j][l r]]. cbn in *. destruct i,j,l,r. exact k. Defined.
Definition cat {T:Type}{a b c d:T}{s t u:boundary a b c d}(p:frame s t)(q:frame t u):frame s u:=
  ((fst(fst p) @ fst(fst q),snd(fst p) @ snd(fst q)),
   (fst(snd p) @ fst(snd q),snd(snd p) @ snd(snd q))).
Definition boundary_map {T V:Type}(f:T->V){a b c d:T}(s:boundary a b c d):boundary (f a) (f b) (f c) (f d):=
  edges (ap f (top s)) (ap f (bottom s)) (ap f (left s)) (ap f (right s)).
Definition mapped {T V:Type}(f:T->V){a b c d:T}{s t:boundary a b c d}(p:frame s t):
  frame (boundary_map f s) (boundary_map f t):=
  ((ap (ap f) (fst(fst p)),ap (ap f) (snd(fst p))),
   (ap (ap f) (fst(snd p)),ap (ap f) (snd(snd p)))).
Definition read {T V:Type}(f:T->V){a b c d:T}{s:boundary a b c d}{t}
  (j:frame (boundary_map f s) t)(z:fill s):fill t:=
  @rebase _ _ _ _ _ (boundary_map f s) t j (sq_ap f z).
Definition face {T V:Type}(f:T->V){a b c d:T}{s s':boundary a b c d}{t t'}
  (u:frame s s')(v:frame t t')(i:frame (boundary_map f s) t)(j:frame (boundary_map f s') t'):=
  cat (mapped f u) j=cat i v.
Definition slide {T V:Type}(f:T->V){a b c d:T}{s s':boundary a b c d}{t t'}
  (u:frame s s')(v:frame t t')(i:frame (boundary_map f s) t)(j:frame (boundary_map f s') t')
  (h:face f u v i j)(z:fill s):
  read f j (rebase u z)=rebase v (read f i z).
Proof.
  revert s' u t t' v i j h. srapply frame_ind.
  intros t t' v. revert t' v. srapply frame_ind. intro i.
  revert t i. srapply frame_ind. intros j h.
  destruct s as [p q r w], j as [[i j][k m]]. cbn in h.
  change (((1@i,1@j),(1@k,1@m))=((1,1),(1,1))) in h.
  refine (ap (fun arg:frame _ _=>read f arg z) _).
  refine (_ @ h). apply path_prod'; apply path_prod'; symmetry; apply concat_1p.
Defined.
Definition chain {T V W:Type}(f:T->V)(g:V->W){a b c d:T}{s:boundary a b c d}{t u}
  (i:frame (boundary_map f s) t)(j:frame (boundary_map g t) u):frame (boundary_map (g o f) s) u:=
  cat (cat (s:=(boundary_map (g o f) s))(t:=boundary_map g (boundary_map f s))
    ((ap_compose f g (top s),ap_compose f g (bottom s)),(ap_compose f g (left s),ap_compose f g (right s)))
    (mapped g i)) j.
Definition sequential {T V W:Type}(f:T->V)(g:V->W){a b c d:T}{s:boundary a b c d}{t u}
  (i:frame (boundary_map f s) t)(j:frame (boundary_map g t) u)(z:fill s):
  read g j (read f i z)=read (g o f) (chain f g i j) z.
Proof.
  revert t i u j. srapply frame_ind. srapply frame_ind.
  destruct s as [p q r w]. cbv beta iota delta [read rebase chain cat unit mapped boundary_map top bottom left right fst snd fill] in z |- *. destruct z. reflexivity.
Defined.
Definition scalar {A B C:Type}(f:A->B)(g:B->C)(h:A->C)(rho:forall a,h a=g(f a))
  {a a':A}{b b':B}{c c':C}(u:a=a')(v:b=b')(w:c=c')
  (i:f a=b)(j:f a'=b')(k:g b=c)(l:g b'=c')
  (alpha:ap f u @ j=i@v)(beta:ap g v @ l=k@w):
  ap h u @ ((rho a' @ ap g j) @ l)=((rho a @ ap g i) @ k) @ w.
Proof.
  destruct u,v,w,i,k. cbn [ap] in *.
  rewrite ((concat_1p j)^ @ alpha),((concat_1p l)^ @ beta). hott_simpl.
Defined.
Local Notation one:=(fun p=>fst (fst p)).
Local Notation two:=(fun p=>snd (fst p)).
Local Notation three:=(fun p=>fst (snd p)).
Local Notation four:=(fun p=>snd (snd p)).
Section TwoMaps.
Context {T V W:Type}(f:T->V)(g:V->W){a b c d:T}{s s':boundary a b c d}{t t' y y'}
  (u:frame s s')(v:frame t t')(w:frame y y')
  (i:frame (boundary_map f s) t)(i':frame (boundary_map f s') t')
  (j:frame (boundary_map g t) y)(j':frame (boundary_map g t') y')
  (h:face f u v i i')(k:face g v w j j').
Definition compose_face:face (g o f) u w (chain f g i j) (chain f g i' j').
Proof.
  apply path_prod'; apply path_prod'.
  all: first [exact (scalar (ap f) (ap g) (ap (g o f)) (ap_compose f g) (one u) (one v) (one w)
    (one i) (one i') (one j) (one j') (ap one h) (ap one k)) |
    exact (scalar (ap f) (ap g) (ap (g o f)) (ap_compose f g) (two u) (two v) (two w)
    (two i) (two i') (two j) (two j') (ap two h) (ap two k)) |
    exact (scalar (ap f) (ap g) (ap (g o f)) (ap_compose f g) (three u) (three v) (three w)
    (three i) (three i') (three j) (three j') (ap three h) (ap three k)) |
    exact (scalar (ap f) (ap g) (ap (g o f)) (ap_compose f g) (four u) (four v) (four w)
    (four i) (four i') (four j) (four j') (ap four h) (ap four k)) ].
Defined.
End TwoMaps.
Local Definition unit_left {T:Type}{a b c d:T}{s t:boundary a b c d}(j:frame s t):cat (unit s) j=j.
Proof. revert t j. srapply frame_ind. reflexivity. Defined.
Local Definition flat_ind {T:Type}{a b c d:T}(s:boundary a b c d)
  (P:forall j:frame s s,cat (unit s) j=cat (unit s) (unit s)->Type)(v:P (unit s) 1):
  forall j h,P j h.
Proof.
  pose (e:=Build_Equiv (frame s s) (frame s s) (cat (unit s))
    (isequiv_homotopic' (equiv_idmap (frame s s)) (fun j=>(unit_left j)^))).
  refine (@equiv_path_ind _ (unit s) _ (fun j=>equiv_path_inverse _ _ oE equiv_ap e _ _) P _).
  exact v.
Defined.
Definition interchange {T V W:Type}(f:T->V)(g:V->W){a b c d:T}{s s':boundary a b c d}{t t' y y'}
  (u:frame s s')(v:frame t t')(w:frame y y')
  (i:frame (boundary_map f s) t)(i':frame (boundary_map f s') t')
  (j:frame (boundary_map g t) y)(j':frame (boundary_map g t') y')
  (h:face f u v i i')(k:face g v w j j')(z:fill s):
  (ap (read g j') (slide f u v i i' h z) @ slide g v w j j' k (read f i z)) @
    ap (rebase w) (sequential f g i j z)=
    sequential f g i' j' (rebase u z) @ slide (g o f) u w (chain f g i j) (chain f g i' j')
      (compose_face f g u v w i i' j j' h k) z.
Proof.
  revert s' u t i t' v i' h y j y' w j' k.
  srapply frame_ind. srapply frame_ind. srapply frame_ind. srapply flat_ind.
  srapply frame_ind. srapply frame_ind. srapply flat_ind.
  destruct s as [p q r l].
  cbv beta iota delta [fill top bottom left right] in z. destruct z. reflexivity.
Defined.
End CDNormalizerSquareInterchange.
