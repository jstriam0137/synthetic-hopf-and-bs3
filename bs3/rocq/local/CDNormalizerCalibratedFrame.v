(** Verify a change of four boundary markings from its four scalar faces. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDNormalizerChangedInterchange CDNormalizerScalarPasting CDCarrierFaceInversion.
Local Open Scope path_scope.
Module CDNormalizerCalibratedFrame.
Import CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.
Local Notation mk4:=CDNormalizerAngularSlide.CDNormalizerAngularSlide.marks.
Local Notation change:=CDNormalizerChangedInterchange.CDNormalizerChangedInterchange.change_face.
Local Notation align:=CDCarrierFaceInversion.CDCarrierFaceInversion.align.
Local Notation scalar_paste:=CDNormalizerScalarPasting.CDNormalizerScalarPasting.compares.
Local Notation p1:=(fun p=>fst(fst p)).
Local Notation p2:=(fun p=>snd(fst p)).
Local Notation p3:=(fun p=>fst(snd p)).
Local Notation p4:=(fun p=>snd(snd p)).
Definition proj1 {A B C D:Type}{a a':A}{b b':B}{c c':C}{d d':D}
  (i:a=a')(j:b=b')(k:c=c')(m:d=d'):ap p1 (mk4 i j k m)=i.
Proof. destruct i,j,k,m. reflexivity. Defined.
Definition proj2 {A B C D:Type}{a a':A}{b b':B}{c c':C}{d d':D}
  (i:a=a')(j:b=b')(k:c=c')(m:d=d'):ap p2 (mk4 i j k m)=j.
Proof. destruct i,j,k,m. reflexivity. Defined.
Definition proj3 {A B C D:Type}{a a':A}{b b':B}{c c':C}{d d':D}
  (i:a=a')(j:b=b')(k:c=c')(m:d=d'):ap p3 (mk4 i j k m)=k.
Proof. destruct i,j,k,m. reflexivity. Defined.
Definition proj4 {A B C D:Type}{a a':A}{b b':B}{c c':C}{d d':D}
  (i:a=a')(j:b=b')(k:c=c')(m:d=d'):ap p4 (mk4 i j k m)=m.
Proof. destruct i,j,k,m. reflexivity. Defined.
Local Definition eta {A B C D:Type}{a b:((A*B)*(C*D))%type}(p:a=b):
  mk4 (ap p1 p) (ap p2 p) (ap p3 p) (ap p4 p)=p.
Proof. destruct p. destruct a as [[a b][c d]]. reflexivity. Defined.
Definition four_equal {A B C D:Type}{a b:((A*B)*(C*D))%type}(p q:a=b)
  (w1:ap p1 p=ap p1 q)(w2:ap p2 p=ap p2 q)(w3:ap p3 p=ap p3 q)(w4:ap p4 p=ap p4 q):p=q.
Proof. refine ((eta p)^ @ _ @ eta q). rewrite w1,w2,w3,w4. reflexivity. Defined.
Local Definition adjust {T:Type}{x y w z:T}{l:x=y}{r:y=z}{m:x=w}{n:w=z}{r':y=z}{m':x=w}
  (lawL:m=m')(lawR:r=r')(v:l@r=m@n):l@r'=m'@n:=
  (whiskerL l lawR)^ @ v @ whiskerR lawL n.
Local Definition same {T:Type}{x y w z:T}{l:x=y}{r:y=z}{m:x=w}{n:w=z}(v:l@r=m@n):adjust 1 1 v=v.
Proof. unfold adjust. rewrite whiskerR_1p,whiskerL_p1. hott_simpl. Defined.
Section Faces.
Context {T V W:Type}(f:T->V)(g:V->W){a b c d:T}{s s':boundary a b c d}{t t' y y'}
  (u:frame s s')(v:frame t t')(w:frame y y')
  (i:frame (boundary_map f s) t)(i':frame (boundary_map f s') t')
  (j:frame (boundary_map g t) y)(j':frame (boundary_map g t') y')
  (h:face f u v i i')(k:face g v w j j')
  {m:frame (boundary_map (g o f) s) y}{n:frame (boundary_map (g o f) s') y'}
  (p:chain f g i j=m)(q:chain f g i' j' = n).
Let hf:=compose_face f g u v w i i' j j' h k.
Definition component1:ap p1 (change (g o f) u w p q hf)=
  align f g (p1 u) (p1 i) (p1 i') (p1 j) (p1 j') (p1 m) (p1 n) (ap p1 p) (ap p1 q)
    (p1 v) (p1 w) (ap p1 h) (ap p1 k).
Proof.
  revert m p n q. intros m [] n []. cbn [ap change].
  refine (proj1 _ _ _ _ @ scalar_paste _ _ _ _ _ _ _ _ _ _ _ @ _).
  symmetry. apply same.
Defined.
Definition component2:ap p2 (change (g o f) u w p q hf)=
  align f g (p2 u) (p2 i) (p2 i') (p2 j) (p2 j') (p2 m) (p2 n) (ap p2 p) (ap p2 q)
    (p2 v) (p2 w) (ap p2 h) (ap p2 k).
Proof.
  revert m p n q. intros m [] n []. cbn [ap change].
  refine (proj2 _ _ _ _ @ scalar_paste _ _ _ _ _ _ _ _ _ _ _ @ _).
  symmetry. apply same.
Defined.
Definition component3:ap p3 (change (g o f) u w p q hf)=
  align f g (p3 u) (p3 i) (p3 i') (p3 j) (p3 j') (p3 m) (p3 n) (ap p3 p) (ap p3 q)
    (p3 v) (p3 w) (ap p3 h) (ap p3 k).
Proof.
  revert m p n q. intros m [] n []. cbn [ap change].
  refine (proj3 _ _ _ _ @ scalar_paste _ _ _ _ _ _ _ _ _ _ _ @ _).
  symmetry. apply same.
Defined.
Definition component4:ap p4 (change (g o f) u w p q hf)=
  align f g (p4 u) (p4 i) (p4 i') (p4 j) (p4 j') (p4 m) (p4 n) (ap p4 p) (ap p4 q)
    (p4 v) (p4 w) (ap p4 h) (ap p4 k).
Proof.
  revert m p n q. intros m [] n []. cbn [ap change].
  refine (proj4 _ _ _ _ @ scalar_paste _ _ _ _ _ _ _ _ _ _ _ @ _).
  symmetry. apply same.
Defined.
End Faces.
End CDNormalizerCalibratedFrame.

