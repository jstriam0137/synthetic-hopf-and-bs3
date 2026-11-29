(** The right-hand vertex path and all its outer incidence squares,
    kept together so that they can be glued over the inner join. *)
From HoTT Require Import Basics Types Homotopy.Join.
Require CDNormalizerJoinPanels CDNormalizerMappedCylinder.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerOuterColumns.
Module J:=CDNormalizerJoinPanels.CDNormalizerJoinPanels.
Module M:=CDNormalizerMappedCylinder.CDNormalizerMappedCylinder.
Section Data.
Context {A T:Type}{x0 x1:A->T}{y z:T}
  (l:forall a,x0 a=x1 a)(p:forall a,x0 a=y)(q:forall a,x1 a=z).
Definition column:={r:y=z & forall a,p a @ r=l a @ q a}.
Definition column_path `{Funext}(d e:column)(w:d.1=e.1)
  (c:forall a,whiskerL (p a) w @ e.2 a=d.2 a):d=e.
Proof.
  destruct d as [d h],e as [e j]. cbn in *. destruct w.
  apply (path_sigma' _ 1),path_forall. intro a. exact ((c a)^ @ concat_1p _).
Defined.
End Data.
Section Map.
Context {A T V:Type}(f:T->V){x0 x1:A->T}{y z:T}
  {l:forall a,x0 a=x1 a}{p:forall a,x0 a=y}{q:forall a,x1 a=z}.
Definition moved {y' z':V}(ey:f y=y')(ez:f z=z')
  {l':forall a,f(x0 a)=f(x1 a)}{p':forall a,f(x0 a)=y'}{q':forall a,f(x1 a)=z'}
  (h:forall a,ap f (l a)=l' a)(j:forall a,ap f (p a)@ey=p' a)(k:forall a,ap f (q a)@ez=q' a)
  (d:column l p q):column l' p' q'.
Proof.
  destruct ey,ez. exists (ap f d.1). intro a.
  exact ((((concat_p1 _)^ @ j a)^ @@ 1) @ M.image f (d.2 a) @
    (h a @@ ((concat_p1 _)^ @ k a))).
Defined.
Definition mapped {l':forall a,f(x0 a)=f(x1 a)}
  {p':forall a,f(x0 a)=f y}{q':forall a,f(x1 a)=f z}
  (h:forall a,ap f (l a)=l' a)(j:forall a,ap f (p a)=p' a)(k:forall a,ap f (q a)=q' a)
  (d:column l p q):column l' p' q' :=
  (ap f d.1;fun a=>(j a)^ @@ 1 @ M.image f (d.2 a) @ (h a @@ k a)).
Definition at_vertex `{Funext} {l':forall a,f(x0 a)=f(x1 a)}
  {p':forall a,f(x0 a)=f y}{q':forall a,f(x1 a)=f z}
  (h:forall a,ap f (l a)=l' a)(j:forall a,ap f (p a)@1=p' a)(k:forall a,ap f (q a)@1=q' a)
  (d:column l p q):
  moved 1 1 h j k d=mapped h (fun a=>(concat_p1 _)^ @ j a) (fun a=>(concat_p1 _)^ @ k a) d:=1.
End Map.
Section Compose.
Context {T U V:Type}(f:T->U)(g:U->V).
Definition chain {x y:T}{p:x=y}{q:f x=f y}{r:g(f x)=g(f y)}
  (a:ap f p=q)(b:ap g q=r):ap (g o f) p=r:=ap_compose f g p @ ap (ap g) a @ b.
Local Definition cube {x y z w:T}{p:x=y}{r:y=w}{l:x=z}{q:z=w}(s:p@r = l@q)
  {p' l' q' p'' l'' q''}(hp:ap f p=p')(hl:ap f l=l')(hq:ap f q=q')
  (kp:ap g p'=p'')(kl:ap g l'=l'')(kq:ap g q'=q''):
  whiskerL p'' (ap_compose f g r)^ @
     (((chain hp kp)^ @@ 1) @ M.image (g o f) s @ (chain hl kl @@ chain hq kq)) =
  (kp^ @@ 1) @ M.image g ((hp^ @@ 1) @ M.image f s @ (hl @@ hq)) @ (kl @@ kq).
Proof.
  destruct hp,hl,hq,kp,kl,kq,p,r,q. cbn in s.
  revert s. srapply (equiv_ind (equiv_concat_r (concat_p1 l)^ _)).
  intro d. destruct d. reflexivity.
Defined.
Definition compose `{Funext} {A:Type}{x0 x1:A->T}{y z:T}
  {l:forall a,x0 a=x1 a}{p:forall a,x0 a=y}{q:forall a,x1 a=z}
  {l' p' q' l'' p'' q''}
  (hl:forall a,ap f (l a)=l' a)(hp:forall a,ap f (p a)=p' a)(hq:forall a,ap f (q a)=q' a)
  (kl:forall a,ap g (l' a)=l'' a)(kp:forall a,ap g (p' a)=p'' a)(kq:forall a,ap g (q' a)=q'' a)
  (d:column l p q):
  mapped g kl kp kq (mapped f hl hp hq d)=mapped (g o f)
    (fun a=>chain (hl a) (kl a)) (fun a=>chain (hp a) (kp a)) (fun a=>chain (hq a) (kq a)) d.
Proof.
  lazymatch goal with |- ?u = ?v=>apply (column_path _ _ _ u v (ap_compose f g d.1)^) end. intro a.
  exact (cube (d.2 a) (hp a) (hl a) (hq a) (kp a) (kl a) (kq a)).
Defined.
End Compose.
End CDNormalizerOuterColumns.
