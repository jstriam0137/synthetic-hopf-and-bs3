From HoTT Require Import Basics Types Pointed Homotopy.Join Homotopy.Suspension
  Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDProjectiveRotations CDJoinedCorrection.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDEulerExterior.
Module J:=CDJoinedCorrection.CDJoinedCorrection.
Module R:=CDProjectiveRotations.CDProjectiveRotations.
Local Notation mark:=equiv_p1_1q.
Local Definition paste {X}{x y:X}{p q r:x=y}(u:p=q)(v:q=r):
  concat_p_pp p 1 1 @ whiskerR (mark u) 1 @ concat_pp_p 1 q 1 @
    whiskerL 1 (mark v) @ concat_p_pp 1 1 r=mark (u@v).
Proof. destruct u,v,p. reflexivity. Defined.
Local Definition join_marks {X}{x y:X}{p q r u w v:x=y}
  (a:p=u)(b:q=w)(c:r=v)(k:u=w)(l:w=v):
  ((a@k@b^) @ (b@l@c^))=a @ (k@l) @ c^.
Proof. destruct a,b,c,k,l. reflexivity. Defined.
Local Definition fuse_marks {X}{x y:X}{p q r u v:x=y}
  (a:p=u)(b:q=v)(c:r=v)(k:u=v):
  ((a@k@b^) @ (b@c^))=a @ k @ c^.
Proof. destruct a,b,c,k. reflexivity. Defined.
Local Definition reverse_cell {X}{x y z w:X}{p:x=y}{q:z=w}{l:x=z}{r:y=w}(k:p@r=l@q):
  q @ r^ = l^ @ p.
Proof. destruct l,r. exact (mark ((mark^-1 k)^)). Defined.
Local Definition reverse {A X}{f g:A->X}(h:f==g){x y:A}(p:x=y):
  concat_Ap (fun a=>(h a)^) p=reverse_cell (concat_Ap h p).
Proof.
  destruct p. cbn [concat_Ap ap]. generalize (h x). generalize (g x). intros t a.
  destruct a. reflexivity.
Defined.
Local Definition reverse_mark {X}{x y:X}{p q:x=y}(k:p=q):reverse_cell (mark k)=mark k^.
Proof. destruct k,p. reflexivity. Defined.
Local Definition identity_cell {A X}{f:A->X}{x y:A}(p:x=y):
  concat_Ap (fun a=>1:(f a=f a)) p=mark (idpath (ap f p)).
Proof. destruct p. reflexivity. Defined.
Definition flagged {X}{x y:X}{u:x=x}{v:y=y}(s:u=1)(t:v=1){p q:x=y}(w:p=q):
  p @ v=u @ q := whiskerL p t @ mark w @ whiskerR s^ q.
Local Definition flagged_11 {X}{x y:X}{p q:x=y}(u:p=q):flagged 1 1 u=mark u.
Proof. destruct u,p. reflexivity. Defined.
Local Definition paste_left {X}{x y:X}{n:x=x}{s:y=y}(e:n=1)(d:s=1)
  {p q r:x=y}(u:p=q)(v:q=r):
  concat_p_pp p s 1 @ whiskerR (flagged e d u) 1 @ concat_pp_p n q 1 @
    whiskerL n (mark v) @ concat_p_pp n 1 r=flagged (e @@ idpath (idpath x)) (d @@ idpath (idpath y)) (u@v).
Proof. revert n e. refine (paths_ind_r _ _ _). revert s d. refine (paths_ind_r _ _ _).
  destruct u,v,p. reflexivity. Defined.
Local Definition parameter {I A B C D:Type}(l:A->C)(F:I->B->D){u v:I}(t:u=v)
  (a a':A)(b:B):
  concat_Ap (fun z=>ap (fun i=>functor_join l (F i) z) t) (zigzag a a' b)=
  flagged (ap_const t (joinl (l a))) (ap_const t (joinl (l a')))
      (J.normalized_beta l (F u) a a' b @ ap (zigzag (l a) (l a')) (ap (fun i=>F i b) t) @
        (J.normalized_beta l (F v) a a' b)^).
Proof.
  destruct t. refine (identity_cell _ @ _).
  cbn [ap ap_const]. refine (_ @ ap (flagged 1 1)
    (whiskerR (concat_p1 _) _ @ concat_pV _)^).
  exact (flagged_11 _)^.
Defined.
Local Definition combine {A B:Type} (u v w:B->B)(h:w==v o u)(i j:A)(q:B):
  concat_Ap (fun z=>functor2_join (fun x:A=>idpath x) h z @ functor_join_compose idmap u idmap v z)
    (zigzag i j q)=mark (J.normalized_beta idmap w i j q @ ap (zigzag i j) (h q) @
      (J.composite_beta idmap u idmap v i j q)^).
Proof.
  rewrite (J.vertical (functor2_join (fun x:A=>idpath x) h)
    (functor_join_compose idmap u idmap v) (zigzag i j q)).
  rewrite (J.angular_change idmap h i j q),(J.angular_fusion idmap u idmap v i j q),paste.
  apply (ap mark),fuse_marks.
Defined.
Local Definition cross_marks {X}{x y:X}{p q r t u v:x=y}
  (a:u=p)(b:q=p)(c:r=t)(d:v=t)(k:p=t):
  ((a @ b^)^ @ (a @ k @ c^)) @ (c @ d^)=b @ k @ d^.
Proof. destruct b,a,c,d,k. reflexivity. Defined.
Local Definition cross {A B:Type}(l:A->A)(u v w:B->B)(s:v o u==w o v)(i j:A)(q:B):
  concat_Ap (fun z=>(functor_join_compose idmap u l v z)^ @
              functor2_join (fun x:A=>idpath (l x)) s z @
              functor_join_compose l v idmap w z) (zigzag i j q)=
  mark (J.composite_beta idmap u l v i j q @ ap (zigzag (l i) (l j)) (s q) @
    (J.composite_beta l v idmap w i j q)^).
Proof.
  pose (h:=functor_join_compose idmap u l v).
  pose (k:=functor2_join (fun x:A=>idpath (l x)) s).
  pose (t:=functor_join_compose l v idmap w).
  rewrite (J.vertical (fun z=>(h z)^ @ k z) t (zigzag i j q)),
    (J.vertical (fun z=>(h z)^) k (zigzag i j q)), (reverse h (zigzag i j q)).
  unfold h,k,t. rewrite (J.angular_fusion idmap u l v i j q),reverse_mark,
    (J.angular_change l s i j q),(J.angular_fusion l v idmap w i j q),!paste.
  apply (ap mark),cross_marks.
Defined.
Local Definition positive {I A B:Type}(u v:B->B)(F:I->B->B){s t:I}(r:s=t)
  (h:F t==v o u)(i j:A)(q:B):
  concat_Ap (fun z=>ap (fun w=>functor_join idmap (F w) z) r @
    (functor2_join (fun x:A=>idpath x) h z @ functor_join_compose idmap u idmap v z)) (zigzag i j q)=
  flagged (ap_const r (joinl i:Join A B) @@ idpath (idpath (joinl i:Join A B)))
    (ap_const r (joinl j:Join A B) @@ idpath (idpath (joinl j:Join A B)))
    (J.normalized_beta idmap (F s) i j q @ ap (zigzag i j) (ap (fun w=>F w q) r @ h q) @
       (J.composite_beta idmap u idmap v i j q)^).
Proof.
  pose (m:=fun z=>functor2_join (fun x:A=>idpath x) h z @ functor_join_compose idmap u idmap v z).
  rewrite (J.vertical (fun z=>ap (fun w=>functor_join idmap (F w) z) r) m (zigzag i j q)).
  unfold m. rewrite (parameter idmap F r i j q),(combine u v (F t) h i j q),paste_left,join_marks,ap_pp.
  reflexivity.
Defined.
Section Actual.
Context `{Univalence}.
Local Notation C:=(Sphere@{Set} 1).
Local Notation O:=two_point_origin@{Set Set Set _}.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation m:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Let zz (a b:C)(x:Y):=R.Zmul O a b x.
Let rot:C->Q->Q:=ltac:(let ty:=type of (zz North North) in let t:=eval cbv beta in ty in
  lazymatch t with forall x,functor_join _ (?r _) x=_ =>exact r end).
Let vb (a b:C)(i j:Bool)(q:Q):=J.composite_beta (idmap:Bool->Bool) (rot b) idmap (rot a) i j q.
Local Opaque R.rotate R.rotate_mul R.phase_sum R.phase_difference J.normalized_beta J.composite_beta.
(** The rotation-composition witness contributes precisely its
    longitude path on an entire transverse meridian. *)
Definition zsum (a b:C)(i j:Bool)(q:Q):=combine (rot b) (rot a) (rot (m a b))
  (R.rotate_mul O a b) i j q.
Definition pre_longitude (a b:C)(q:Q):rot (m a a) q=rot (m a b) (rot (m a (bar b)) q):=
  ap (fun i=>rot i q) (R.phase_sum a b)^ @ R.rotate_mul O _ _ q.
Definition pre_meridian (a b:C)(i j:Bool)(q:Q):=
  positive (rot (m a (bar b))) (rot (m a b)) rot (R.phase_sum a b)^
    (R.rotate_mul O (m a b) (m a (bar b))) i j q.
Definition xz (s:C)(i j:Bool)(q:Q):=ltac:(
  let k:=constr:(R.mirror_rotate O s) in let ty:=type of k in let t:=eval cbv beta zeta in ty in
  lazymatch t with forall z,functor_join ?r ?id (?u z) = ?w (functor_join ?r ?id z) =>
    exact (cross r u (functor_join r id) w k i j q) end).
End Actual.
End CDEulerExterior.
