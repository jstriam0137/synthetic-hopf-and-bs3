(** The square read from two outer edges of a column, including its
    four markings after mapping the column into a larger cone. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDNormalizerOuterColumns CDJoinedCorrection.
Local Open Scope path_scope.
Module CDNormalizerColumnSquare.
Module C:=CDNormalizerOuterColumns.CDNormalizerOuterColumns.
Module M:=C.M.
Module J:=CDJoinedCorrection.CDJoinedCorrection.
Definition read {A T:Type}{x0 x1:A->T}{y z:T}{l:forall a,x0 a=x1 a}
  {p:forall a,x0 a=y}{q:forall a,x1 a=z}(c:C.column l p q)(i j:A):
  PathSquare (l i) (l j) (p i @ (p j)^) (q i @ (q j)^):=
  sq_path (J.across (c.2 i) (c.2 j))^.
Definition pair_mark {T V:Type}(f:T->V){x y t:T}{t':V}(e:f t=t')
  (p:x=t)(q:y=t){p':f x=t'}{q':f y=t'}(a:ap f p @ e=p')(b:ap f q @ e=q'):
  ap f (p@q^)=p'@(q')^.
Proof.
  destruct e. exact (J.pair_path f p q @
    ap011 (fun l r=>l@r^) ((concat_p1 _)^ @ a) ((concat_p1 _)^ @ b)).
Defined.
Local Definition cell {T V:Type}(f:T->V){x0 x1 y0 y1 z0 z1:T}
  {l:x0=x1}{r:y0=y1}{m:z0=z1}{p:x0=z0}{q:x1=z1}{u:y0=z0}{v:y1=z1}
  (a:p@m=l@q)(b:u@m=r@v)
  {l' r' p' q' u' v'}(hl:ap f l=l')(hr:ap f r=r')(hp:ap f p=p')
  (hq:ap f q=q')(hu:ap f u=u')(hv:ap f v=v'):
  sq_GGGG hl hr (J.pair_path f p u @ ap011 (fun l r=>l@r^) hp hu)
    (J.pair_path f q v @ ap011 (fun l r=>l@r^) hq hv) (sq_ap f (sq_path (J.across a b)^))=
    sq_path (J.across ((hp^ @@ 1) @ M.image f a @ (hl @@ hq))
      ((hu^ @@ 1) @ M.image f b @ (hr @@ hv)))^.
Proof.
  destruct hl,hr,hp,hq,hu,hv,l,r,m. revert q a v b.
  intro q. srapply (equiv_ind equiv_p1_1q). intro a. destruct a.
  intro v. srapply (equiv_ind equiv_p1_1q). intro b. destruct b.
  destruct p. revert y0 u. refine (paths_ind_r _ _ _). reflexivity.
Defined.
Definition mapped {A T V:Type}(f:T->V){x0 x1:A->T}{y z:T}
  {l:forall a,x0 a=x1 a}{p:forall a,x0 a=y}{q:forall a,x1 a=z}
  {y' z':V}(ey:f y=y')(ez:f z=z'){l' p' q'}
  (h:forall a,ap f (l a)=l' a)(j:forall a,ap f (p a)@ey=p' a)(k:forall a,ap f (q a)@ez=q' a)
  (c:C.column l p q)(a b:A):
  sq_GGGG (h a) (h b) (pair_mark f ey (p a) (p b) (j a) (j b))
    (pair_mark f ez (q a) (q b) (k a) (k b)) (sq_ap f (read c a b))=
  read (C.moved f ey ez h j k c) a b.
Proof.
  destruct ey,ez.
  exact (cell f (c.2 a) (c.2 b) (h a) (h b) ((concat_p1 _)^ @ j a)
    ((concat_p1 _)^ @ k a) ((concat_p1 _)^ @ j b) ((concat_p1 _)^ @ k b)).
Defined.
Section Geometry.
Context {S V:Type}(f g:S->V){x y z:S}(p:x=y)(q:z=y)
  {l:f x=g x}{m:f y=g y}{r:f z=g z}
  {pf pg qf qg}(u:ap f p=pf)(v:ap g p=pg)(w:ap f q=qf)(t:ap g q=qg)
  (a:pf@m=l@pg)(b:qf@m=r@qg).
Let A:=whiskerR u m @ a @ whiskerL l v^.
Let B:=whiskerR w m @ b @ whiskerL r t^.
Definition from_column:
  sq_GGGG 1 1 (J.pair_path f p q @ ap011 (fun i j=>i@j^) u w)
    (J.pair_path g p q @ ap011 (fun i j=>i@j^) v t)
    (sq_path (CDNormalizerOuterCylinder.CDNormalizerOuterCylinder.zig f g p q l m r A B)^)
  =sq_path (J.across a b)^.
Proof.
  unfold A,B. clear A B. destruct u,v,w,t,p,q. revert l a r b. cbn [ap].
  srapply (M.rim_ind m). srapply (M.rim_ind m).
  unfold CDNormalizerOuterCylinder.CDNormalizerOuterCylinder.zig,J.pair_path.
  cbn [ap inverse concat ap_V ap_pp]. let ty:=type of m in
    lazymatch ty with _ = ?v=>generalize m; generalize v end.
  intros h []. reflexivity.
Defined.
End Geometry.
End CDNormalizerColumnSquare.
