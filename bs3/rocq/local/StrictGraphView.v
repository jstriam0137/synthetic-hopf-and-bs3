From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
Require GraphConeCoordinates ConeBoundaryRestriction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module StrictGraphView.
Local Notation data:=GraphConeCoordinates.GraphConeCoordinates.data.
Definition aligned {X}{a b u v:X}(p:a=u)(q:b=v)(w:u=v):a=b.
Proof. destruct p,q. exact w. Defined.
Definition closes {X}{a b u v:X}(p:a=u)(q:b=v)(h:a=b)(w:u=v):
 (h=aligned p q w)<~>(h @ q=p @ w).
Proof. destruct p,q. exact (equiv_concat_lr (concat_p1 _) (concat_1p _)^). Defined.
Section Source.
Context `{Funext}{E V X:Type}(l r:E->V)(k:V->X)(w:forall e,k(l e)=k(r e)).
Definition chart:={g:Coeq l r->X & {u:forall v,g(coeq v)=k v &
 forall e,ap g (cglue e)=aligned (u(l e)) (u(r e)) (w e)}}.
Definition coding:chart<~>data l r k w.
Proof.
 refine (equiv_functor_sigma_id (fun g=>equiv_functor_sigma_id (fun n=>
  equiv_functor_forall_id (fun e=>closes (n(l e)) (n(r e)) (ap g (cglue e)) (w e))))).
Defined.
Local Instance unique:Contr chart:=contr_equiv' _ coding^-1 (Contr0:=GraphConeCoordinates.GraphConeCoordinates.unique l r k w).
Definition compare(d e:chart)(z:Coeq l r):d.1 z=e.1 z:=ap10(ap pr1(@path_contr _ unique d e)) z.
Local Definition at_path {d e:chart}(p:d=e)(v:V):
 ap10(ap pr1 p)(coeq v) @ e.2.1 v=d.2.1 v.
Proof. destruct p. apply concat_1p. Defined.
Definition matches {one:IsTrunc 1 X}(d e:chart)(h:d.1==e.1)
 (u:forall v,h(coeq v) @ e.2.1 v=d.2.1 v):forall z, compare d e z=h z.
Proof.
 simple refine (@Coeq_ind_hprop _ _ l r (fun z=>compare d e z=h z) _ _).
 intro v. apply (equiv_inj (equiv_concat_r (e.2.1 v) _)).
 exact (at_path (@path_contr _ unique d e) v @ (u v)^).
Defined.
End Source.

Section Target.
Context {X Y:Type}(f:X->Y).
Definition vertex {a x:X}(p:a=x){u:Y}(n:f x=u):f a=u.
Proof. destruct p. exact n. Defined.
Definition edge {Z}(g:Z->X){a b:Z}(p:a=b){x y:X}(i:g a=x)(j:g b=y)(w:x=y)
 (b0:ap g p=aligned i j w){u v:Y}(n:f x=u)(m:f y=v)(s:u=v)(h:ap f w @ m= n @ s):
 ap (f o g) p @ vertex j m=vertex i n @ s.
Proof.
 destruct i,j.
 exact (ConeBoundaryRestriction.ConeBoundaryRestriction.whisker_edge g f p w b0 n m s h).
Defined.
End Target.
Section Map.
Context `{Funext}{E V X Y:Type}(l r:E->V)(k:V->X)(w:forall e,k(l e)=k(r e))
 (v:V->Y)(s:forall e,v(l e)=v(r e))(f:X->Y)
 (n:forall z,f(k z)=v z)(h:forall i,ap f(w i) @ n(r i) = n(l i) @ s i).
Local Notation C:=(chart l r k w).
Local Notation D:=(data l r v s).
Definition image(c:C):D:=(f o c.1;((fun z=>vertex f (c.2.1 z) (n z));
  fun e=>edge f c.1 (cglue e) (c.2.1(l e)) (c.2.1(r e)) (w e) (c.2.2 e) _ _ _ (h e))).
Local Instance target_unique:Contr D:=GraphConeCoordinates.GraphConeCoordinates.unique l r v s.
Local Definition natural_at {c d:C}(p:c=d)(z:Coeq l r):
 ap10 (ap pr1(ap image p)) z=ap f(ap10(ap pr1 p) z).
Proof. destruct p. reflexivity. Defined.
Definition natural (c d:C)(z:Coeq l r):
 GraphConeCoordinates.GraphConeCoordinates.comparison l r (image c) (image d) z=ap f(compare l r k w c d z).
Proof.
 pose (p:=@path_contr _ (unique l r k w) c d).
 refine (ap (fun t:image c=image d=>ap10(ap pr1 t) z) _ @ natural_at p z).
 apply path_ishprop.
Defined.
End Map.
End StrictGraphView.
