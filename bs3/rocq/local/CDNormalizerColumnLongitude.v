(** Read the inverse of an outer join homotopy directly from its
    selected geometric column, with all four boundary paths. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.
Require CDNormalizerColumnSquare.
Local Open Scope path_scope.
Module CDNormalizerColumnLongitude.
Module S:=CDNormalizerColumnSquare.CDNormalizerColumnSquare.
Module C:=S.C.
Module J:=S.J.
Module O:=CDNormalizerOuterCylinder.CDNormalizerOuterCylinder.
Definition reverse {T:Type}{a b c d:T}{l:a=b}{r:c=d}{p:a=c}{q:b=d}
  (z:PathSquare l r p q):PathSquare l^ r^ q p.
Proof. destruct z. exact (sq_path 1). Defined.
Definition reverse_marks {T:Type}{a b c d:T}{l l':a=b}{r r':c=d}
  {p p':a=c}{q q':b=d}(i:l=l')(j:r=r')(k:p=p')(m:q=q')(z:PathSquare l r p q):
  reverse (sq_GGGG i j k m z)=sq_GGGG (ap inverse i) (ap inverse j) m k (reverse z).
Proof. destruct i,j,k,m. reflexivity. Defined.
Definition reverse_map {X Y:Type}(f:X->Y){a b c d:X}{l:a=b}{r:c=d}{p:a=c}{q:b=d}
  (z:PathSquare l r p q):
  sq_GGGG (ap_V f l) (ap_V f r) 1 1 (sq_ap f (reverse z))=reverse (sq_ap f z).
Proof. destruct z. reflexivity. Defined.
Definition inverse_motion {X T:Type}{f g:X->T}(h:f==g){i j:X}(p:i=j):
  sq_path (concat_Ap (fun x=>(h x)^) p)^=reverse (sq_path (concat_Ap h p)^).
Proof.
  destruct p. cbn [concat_Ap ap]. generalize (h i). generalize (g i). intros t []. reflexivity.
Defined.
Local Definition marks {T:Type}{a b c d:T}{l:a=b}{r:c=d}{p p':a=c}{q q':b=d}
 (u:p=p')(v:q=q')(h:p'@r=l@q'):
 (u @@ 1) @ h @ (1 @@ v^) = whiskerR u r @ h @ whiskerL l v^.
Proof. destruct u,v. reflexivity. Defined.
Section Join.
Context {A B:Type}(v:A->A)(w:B->B).
Let F:=functor_join v w.
Context (l:forall i:A,@joinl A B (v i)=joinl i)
  (c:forall b:B,C.column l (fun i=>jglue (v i) (w b)) (fun i=>jglue i b)).
Let edge (a:A)(b:B):ap F (jglue a b) @ (c b).1=l a @ ap idmap (jglue a b):=
  (functor_join_beta_jglue v w a b @@ 1) @ (c b).2 a @ (1 @@ (ap_idmap (jglue a b))^).
Definition motion:=O.sweep F idmap l (fun b=>(c b).1) edge.
Let left (i j:A)(b:B):ap F (zigzag i j b)=zigzag (v i) (v j) (w b):=
  J.pair_path F _ _ @ ap011 (fun l r=>l@r^) (functor_join_beta_jglue v w i b) (functor_join_beta_jglue v w j b).
Let right (i j:A)(b:B):ap idmap (zigzag i j b)=zigzag i j b:=
  J.pair_path idmap _ _ @ ap011 (fun l r=>l@r^) (ap_idmap (jglue i b)) (ap_idmap (jglue j b)).
Definition forward (i j:A)(b:B):
  sq_GGGG 1 1 (left i j b) (right i j b) (sq_path (concat_Ap motion (zigzag i j b))^)=S.read (c b) i j.
Proof.
  unfold motion. rewrite (O.rectangle_beta F idmap l (fun b=>(c b).1) edge i j b).
  unfold O.rectangle,edge. rewrite !marks.
  exact (S.from_column F idmap (jglue i b) (jglue j b) _ _ _ _ ((c b).2 i) ((c b).2 j)).
Defined.
Definition backward (i j:A)(b:B):
  sq_GGGG 1 1 (right i j b) (left i j b) (sq_path (concat_Ap (fun z=>(motion z)^) (zigzag i j b))^)=
    reverse (S.read (c b) i j).
Proof.
  refine (ap (sq_GGGG 1 1 (right i j b) (left i j b)) (inverse_motion motion (zigzag i j b)) @ _).
  refine ((reverse_marks 1 1 _ _ _)^ @ ap reverse (forward i j b)).
Defined.
End Join.
End CDNormalizerColumnLongitude.
