(** Four-edge description of the unnormalized reading through two
    successive outer-column charts. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDCarrierDoubleRead CDNormalizerSquareInterchange.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerRawSquare.
Module I:=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.
Module R:=CDCarrierDoubleRead.CDCarrierDoubleRead.
Import R.
Local Notation chain1:=CDNormalizerOuterColumns.CDNormalizerOuterColumns.chain.
Definition boundary {A T:Type}(s:shape A T)(a b:A):I.boundary (s1 s a) (s0 s a) (s1 s b) (s0 s b):=
  I.edges (sl s a)^ (sl s b)^ (sq s a @ (sq s b)^) (sp s a @ (sp s b)^).
Definition marks {A T V:Type}{s:shape A T}{f:T->V}(c:chart s f)(a b:A):
  I.frame (I.boundary_map f (boundary s a b)) (boundary (target c) a b):=
  ((vmark f (betaL c a),vmark f (betaL c b)),(pair f (betaQ c a) (betaQ c b),pair f (betaP c a) (betaP c b))).
Definition four {A B C D:Type}{a a':A}{b b':B}{c c':C}{d d':D}
 (w:a=a')(x:b=b')(y:c=c')(z:d=d'):((a,b),(c,d))=((a',b'),(c',d')):=
 path_prod' (path_prod' w x) (path_prod' y z).
Definition square {T V W:Type}(f:T->V)(g:V->W){a b c d:T}{l:a=b}{r:c=d}{p:a=c}{q:b=d}
 {l' r' p' q' l'' r'' p'' q''}(bl:ap f l=l')(br:ap f r=r')(bp:ap f p=p')(bq:ap f q=q')
 (cl:ap g l'=l'')(cr:ap g r'=r'')(cp:ap g p'=p'')(cq:ap g q'=q'')(z:PathSquare l r p q):
 square_chain f g bl br bp bq cl cr cp cq z=
 @I.sequential _ _ _ f g _ _ _ _ (I.edges l r p q) (I.edges l' r' p' q') (I.edges l'' r'' p'' q'')
   ((bl,br),(bp,bq)) ((cl,cr),(cp,cq)) z.
Proof. destruct bl,br,bp,bq,cl,cr,cp,cq,z. reflexivity. Defined.
Section Both.
Context {A T V W:Type}{s:shape A T}{f:T->V}{g:V->W}
  (c:chart s f)(d:chart (target c) g)(a b:A).
Definition adjustments:
  I.chain f g (marks c a b) (marks d a b)=marks (fused c d) a b:=
  four (vertical_chain f g (sl s a) (betaL c a) (betaL d a))
    (vertical_chain f g (sl s b) (betaL c b) (betaL d b))
    (pair_chain f g (sq s a) (sq s b) (betaQ c a) (betaQ c b) (betaQ d a) (betaQ d b))
    (pair_chain f g (sp s a) (sp s b) (betaP c a) (betaP c b) (betaP d a) (betaP d b)).
Definition coherence (z:observation s a b):=
  equivalent c d a b z = I.sequential f g (marks c a b) (marks d a b) z @
    ap (fun u=>@I.read _ _ (g o f) _ _ _ _ (boundary s a b) (boundary (target d) a b) u z) adjustments.
End Both.
Definition reads `{Funext}{A T V W:Type}(f:T->V)(g:V->W)(s:shape A T)(v:col s):
 forall (c:chart s f)(d:chart (target c) g)(a b:A)(z:observation s a b),coherence c d a b z.
Proof.
 refine (col_ind (fun s _=>forall (c:chart s f)(d:chart (target c) g)(a b:A)(z:observation s a b),coherence c d a b z) _ s v).
 intro y. srapply contract_chart. srapply contract_chart. intros a b z.
 unfold coherence,equivalent. rewrite square. apply whiskerL. reflexivity.
Defined.
End CDNormalizerRawSquare.