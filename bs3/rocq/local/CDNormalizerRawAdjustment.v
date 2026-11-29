(** Move the two equatorial incidence rebasings and the four changes
    of composite chart through the sequential square reader. *)
From HoTT Require Import Basics Types Cubical.PathSquare.
Require CDNormalizerRawSquare CDCarrierAngularChanges.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerRawAdjustment.
Module S:=CDNormalizerRawSquare.CDNormalizerRawSquare.
Module I:=S.I.
Module G:=CDCarrierAngularChanges.CDCarrierAngularChanges.
Local Notation edge:=CDNormalizerOuterColumns.CDNormalizerOuterColumns.chain.
Local Notation read:=(@I.read).
Section Changes.
Context {T V W:Type}(f:T->V)(g:V->W){a b c d:T}{l:a=b}{r:c=d}{p:a=c}{q:b=d}
 {l' r' p' q' l'' r'' p'' q''}
 (iu:ap f l=l')(id:ap f r=r')(il:ap f p=p')(ir:ap f q=q')
 (ju:ap g l'=l'')(jd:ap g r'=r'')(jl jl':ap g p'=p'')(jr jr':ap g q'=q'')
 (el:jl=jl')(er:jr=jr').
Local Notation s:=(I.edges l r p q). Local Notation t:=(I.edges l' r' p' q'). Local Notation v:=(I.edges l'' r'' p'' q'').
Local Notation i:=((iu,id),(il,ir)). Local Notation j:=((ju,jd),(jl,jr)). Local Notation j':=((ju,jd),(jl',jr')).
Context {au au':ap (g o f) l=l''}{ad ad':ap (g o f) r=r''}
 {al al':ap (g o f) p=p''}{ar ar':ap (g o f) q=q''}
 (bu:edge f g iu ju=au)(bd:edge f g id jd=ad)(bl:edge f g il jl'=al)(br:edge f g ir jr'=ar)
 (du:au=au')(dd:ad=ad')(dl:al=al')(dr:ar=ar')(z:PathSquare l r p q).
Let obs (m:I.frame (I.boundary_map (g o f) s) v):=read _ _ (g o f) _ _ _ _ s v m z.
Let src (u:ap g p'=p'')(v0:ap g q'=q''):=sq_GGGG ju jd u v0 (sq_ap g (read _ _ f _ _ _ _ s t i z)).
Let tgt (v1:ap (g o f) l=l'')(v2:ap (g o f) r=r'')(v3:ap (g o f) p=p'')(v4:ap (g o f) q=q''):=
  sq_GGGG v1 v2 v3 v4 (sq_ap (g o f) z).
Definition combine:
 ap011 src el er @ ((@I.sequential _ _ _ f g _ _ _ _ s t v i j' z @ ap obs (S.four bu bd bl br)) @
    G.four tgt du dd dl dr) =
 @I.sequential _ _ _ f g _ _ _ _ s t v i j z @
   ap obs (S.four (bu @du) (bd @dd) ((ap (edge f g il) el @ bl) @ dl) ((ap (edge f g ir) er @ br) @ dr)).
Proof. destruct el,er,bu,bd,bl,br,du,dd,dl,dr. cbn [ap ap011 S.four G.four]. hott_simpl. Defined.
End Changes.
End CDNormalizerRawAdjustment.
