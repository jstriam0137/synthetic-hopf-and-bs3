(** A suspension cell in a pullback is determined by its two reference
    points, their marked overlap values, and the path along its equator. *)
From HoTT Require Import Basics Types Limits.Pullback.
Local Open Scope path_scope.

Definition glue_marked {L R I:Type} (i:L->I) (j:R->I)
  (u v:Pullback i j) {x y:I} (c:x=i u.1) (d:y=i v.1) (m:x=y) : Pullback i j :=
  (u.1;v.2.1;(c^ @ m) @ (d @ v.2.2)).

Definition change_marks {L R I:Type} (i:L->I) (j:R->I)
  {u v u' v':Pullback i j} (dn:u=u') (ds:v=v') {x y x' y':I}
  (c:x=i u.1) (d:y=i v.1) (c':x'=i u'.1) (d':y'=i v'.1)
  (m:x=y) (m':x'=y') (wx:x=x') (wy:y=y')
  (hn:wx=(c @ ap (fun z:Pullback i j=>i z.1) dn) @ c'^)
  (hs:wy=(d @ ap (fun z:Pullback i j=>i z.1) ds) @ d'^)
  (cross:m @ wy=wx @ m') :
  glue_marked i j u v c d m=glue_marked i j u' v' c' d' m'.
Proof.
  destruct dn,ds,wx,wy. cbn in hn,hs.
  try rewrite concat_p1 in hn. try rewrite concat_p1 in hs.
  assert (cc:c=c') by exact ((concat_p1 c)^ @ (1 @@ (concat_Vp c')^) @
    (concat_pp_p c c'^ c')^ @ (hn^ @@ 1) @ concat_1p c').
  assert (dd:d=d') by exact ((concat_p1 d)^ @ (1 @@ (concat_Vp d')^) @
    (concat_pp_p d d'^ d')^ @ (hs^ @@ 1) @ concat_1p d').
  destruct cc,dd. exact (ap (glue_marked i j u v c d)
    ((concat_p1 m)^ @ cross @ concat_1p m')).
Defined.

Local Definition ending_at {A:Type} (a:A) (P:forall b:A,b=a->Type) (e:P a 1) : forall b p,P b p.
Proof. intros b p. revert P e. destruct p. intros P e. exact e. Defined.

Local Definition whisker_marks {I J} (h:I->J) {a b n s t:I}
  {n' s' t':J} (px:n'=h n) (py:s'=h s) (pz:t'=h t)
  (c:a = n) (d:b=s) (v:s=t) (m:a=b) :
  (px @ ap h ((c^ @ m) @ (d @ v))) @ pz^ =
  (((ap h c @ px^)^ @ ap h m) @ ((ap h d @ py^) @ ((py @ ap h v) @ pz^))).
Proof. destruct c,d,v,m. revert n' px s' py t' pz. refine (ending_at (h a) _ _). refine (ending_at (h a) _ _). refine (ending_at (h a) _ _). reflexivity. Defined.

Definition map_marks {L R I L' R' I':Type} (i:L->I) (j:R->I)
  (i':L'->I') (j':R'->I') (h:I->I') (k:L->L') (l:R->R')
  (p:i' o k==h o i) (q:j' o l==h o j) (u v:Pullback i j)
  {x y:I} (c:x=i u.1) (d:y=i v.1) (m:x=y) :
  functor_pullback i j i' j' h k l p q (glue_marked i j u v c d m) =
  glue_marked i' j' (functor_pullback i j i' j' h k l p q u)
    (functor_pullback i j i' j' h k l p q v)
    (ap h c @ (p u.1)^) (ap h d @ (p v.1)^) (ap h m).
Proof.
  apply (path_sigma' _ 1), (path_sigma' _ 1).
  exact (whisker_marks h (p u.1) (p v.1) (q v.2.1) c d v.2.2 m).
Defined.

Local Definition regroup {I:Type} {x y l r s:I} (c:x=l) (d:y=r) (m:x=y) (v:r=s) :
  c^ @ (m @ (v^ @ d^)^) = (c^ @ m) @ (d @ v).
Proof. destruct c,d,m,v. reflexivity. Defined.

Definition chart_marks {L R I:Type} (i:L->I) (j:R->I)
  (u v:Pullback i j) {x y:I} (c:x=i u.1) (d:y=i v.1) (m:x=y) :
  (u.1; v.2.1; c^ @ (m @ (v.2.2^ @ d^)^)) = glue_marked i j u v c d m
    :> Pullback i j.
Proof.
  apply (path_sigma' _ 1), (path_sigma' _ 1).
  exact (regroup c d m v.2.2).
Defined.

Definition equivalence_span_map {L R I L' R' I':Type} (i:L->I) (j:R->I)
  (i':L'->I') (j':R'->I') (h:I<~>I') (k:L<~>L') (l:R<~>R')
  (p:i' o k==h o i) (q:j' o l==h o j) (s:Pullback i j) :
  equiv_pullback h k l p q s = functor_pullback i j i' j' h k l p q s.
Proof.
  apply (path_sigma' _ 1), (path_sigma' _ 1).
  exact (concat_p_pp (p s.1) (ap h s.2.2) (q s.2.1)^).
Defined.







