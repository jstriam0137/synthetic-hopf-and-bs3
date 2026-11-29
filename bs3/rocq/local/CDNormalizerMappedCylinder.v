(** Postcomposition of the two edge squares commutes with taking
    the naturality square on their zigzag. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.
Require CDNormalizerOuterCylinder.
Local Open Scope path_scope.
Module CDNormalizerMappedCylinder.
Module O:=CDNormalizerOuterCylinder.CDNormalizerOuterCylinder.
Local Definition rim_ind {T:Type}{x y:T}(m:x=y)
  (P:forall l:x=y,1@m=l@1->Type)
  (t:P m (equiv_concat_lr (concat_1p m) (concat_p1 m)^ 1)):
  forall l a,P l a.
Proof.
  intro l. srapply (equiv_ind (equiv_concat_lr (concat_1p m) (concat_p1 l)^)).
  intro p. destruct p. exact t.
Defined.
Definition image {X Y:Type}(j:X->Y){x y z w:X}
  {l:x=y}{m:y=w}{n:x=z}{r:z=w}(a:l@m = n@r):
  ap j l @ ap j m=ap j n @ ap j r:=
  (ap_pp j l m)^ @ ap (ap j) a @ ap_pp j n r.
Definition map_edge {X T Y:Type}(f g:X->T)(j:T->Y){x y:X}(p:x=y)
  {l:f x=g x}{m:f y=g y}(a:ap f p @ m=l @ ap g p):
  ap (j o f) p @ ap j m=ap j l @ ap (j o g) p:=
  whiskerR (ap_compose f j p) _ @ image j a @ whiskerL _ (ap_compose g j p)^.
Definition map_zig {X T Y:Type}(f g:X->T)(j:T->Y){x y z:X}(p:x=y)(q:z=y)
  (l:f x=g x)(m:f y=g y)(r:f z=g z)
  (a:ap f p @ m=l @ ap g p)(b:ap f q @ m=r @ ap g q):
  map_edge f g j (p@q^) (O.zig f g p q l m r a b)=
    O.zig (j o f) (j o g) p q (ap j l) (ap j m) (ap j r)
      (map_edge f g j p a) (map_edge f g j q b).
Proof.
  destruct p,q. revert l a r b. cbn [ap]. srapply (rim_ind m).
  srapply (rim_ind m). unfold O.zig,map_edge,image.
  cbn [ap_compose ap inverse concat].
  let ty:=type of m in lazymatch ty with _ = ?v=>generalize m; generalize v end.
  intros u []. reflexivity.
Defined.
Local Definition square_image {X Y:Type}(j:X->Y){a b c d:X}
  {l:a=b}{r:c=d}{s:a=c}{t:b=d}(z:PathSquare l r s t):
  sq_ap j z=sq_path (image j (sq_path^-1 z)^)^.
Proof. destruct z. reflexivity. Defined.
Local Definition compose_marks {V:Type}{a b c d:V}
  {l l' l'':a=b}{r r' r'':c=d}{s s' s'':a=c}{t t' t'':b=d}
  (u:l=l')(v:r=r')(w:s=s')(x:t=t')(i:l'=l'')(k:r'=r'')(bnd:s'=s'')(p:t'=t'')
  (z:PathSquare l r s t):
  sq_GGGG i k bnd p (sq_GGGG u v w x z)=sq_GGGG (u@i) (v@k) (w@bnd) (x@p) z.
Proof. destruct u,v,w,x,i,k,bnd,p. reflexivity. Defined.
Local Definition push_marks {V Y:Type}(j:V->Y){a b c d:V}
  {l l':a=b}{r r':c=d}{s s':a=c}{t t':b=d}
  (u:l=l')(v:r=r')(w:s=s')(x:t=t')(z:PathSquare l r s t):
  sq_ap j (sq_GGGG u v w x z)=
  sq_GGGG (ap (ap j) u) (ap (ap j) v) (ap (ap j) w) (ap (ap j) x) (sq_ap j z).
Proof. destruct u,v,w,x. reflexivity. Defined.
Local Definition correct {V:Type}{a b c d:V}{l:a=b}{r:c=d}{s s':a=c}{t t':b=d}
  (u:s'=s)(v:t'=t)(h:s@r=l@t):
  sq_GGGG 1 1 u v (sq_path (whiskerR u r @ h @ whiskerL l v^)^)=sq_path h^.
Proof. destruct u,v. cbn [whiskerR whiskerL inverse]. rewrite concat_1p,concat_p1. reflexivity. Defined.
Definition marked_image {X T Y:Type}(f g:X->T)(j:T->Y){x y:X}(p:x=y)
  {l:f x=g x}{r:f y=g y}(a:ap f p @ r=l @ ap g p):
  sq_GGGG 1 1 (ap_compose f j p) (ap_compose g j p) (sq_path (map_edge f g j p a)^)=
  sq_ap j (sq_path a^).
Proof.
  refine (correct _ _ (image j a) @ _).
  refine (_ @ (square_image j (sq_path a^))^). rewrite eissect,inv_V. reflexivity.
Defined.
Definition marked_zig {X T Y:Type}(f g:X->T)(j:T->Y){x y z:X}(p:x=y)(q:z=y)
  (l:f x=g x)(m:f y=g y)(r:f z=g z)
  (a:ap f p @ m=l @ ap g p)(b:ap f q @ m=r @ ap g q):
  sq_GGGG 1 1 (ap_compose f j (p@q^)) (ap_compose g j (p@q^))
    (sq_path (O.zig (j o f) (j o g) p q (ap j l) (ap j m) (ap j r)
      (map_edge f g j p a) (map_edge f g j q b))^)=
    sq_ap j (sq_path (O.zig f g p q l m r a b)^).
Proof. rewrite <-(map_zig f g j p q l m r a b). apply marked_image. Defined.
End CDNormalizerMappedCylinder.
