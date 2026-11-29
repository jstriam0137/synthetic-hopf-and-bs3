From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module OuterConeContraction.
Section Coordinates.
Context {N Q:Type}.
Definition ray (x:N+Q):Join N Q:=match x with inl n=>joinl n|inr q=>joinr q end.
Definition wire (x y:N+Q):Type:=
 match x,y with inl n,inl m=>n=m | inr q,inr r=>q=r | _,_=>Unit end.
Definition segment (x y:N+Q):wire x y->ray x=ray y.
Proof. destruct x as [n|q],y as [m|r];cbn;[exact (ap joinl)|exact (fun _=>jglue n r)|exact (fun _=>(jglue m q)^)|exact (ap joinr)]. Defined.
Definition chart (q:Q)(x:N+Q):Type:=match x with inl _=>Unit | inr u=>u=q end.
Definition permits (q:Q)(x y:N+Q):wire x y->chart q x->chart q y->Type.
Proof. destruct x as [n|u],y as [m|v];[exact (fun _ _ _=>Unit)|exact (fun _ _ _=>Unit)|exact (fun _ _ _=>Unit)|].
 exact (fun p a b=>p @ b=a). Defined.
Definition radius (q:Q)(x:N+Q):chart q x->ray x=joinr q.
Proof. destruct x as [n|u];[exact (fun _=>jglue n q)|exact (ap joinr)]. Defined.
Definition walk (q:Q)(x y:N+Q)(e:wire x y)(a:chart q x)(b:chart q y)(m:permits q x y e a b):
 segment x y e @ radius q y b=radius q x a.
Proof.
 destruct x as [n|u],y as [k|v];cbn in *.
 - destruct e. apply concat_1p.
 - destruct b. apply concat_p1.
 - destruct a. apply concat_Vp.
 - exact ((ap_pp (@joinr N Q) e b)^ @ ap (ap (@joinr N Q)) m).
Defined.
Definition law_prop (one:IsTrunc 1 Q)(q:Q)(x y:N+Q)(e:wire x y)(a:chart q x)(b:chart q y):IsHProp(permits q x y e a b).
Proof. destruct x,y;exact _. Defined.
End Coordinates.

Section Graph.
Context `{Funext}{N Q V E:Type}(l r:E->V)(tag:V->N+Q)(wire_e:forall e,wire(tag(l e))(tag(r e))).
Definition weights (q:Q):=forall v,chart q (tag v).
Definition laws (q:Q)(w:weights q):=forall e,permits q _ _ (wire_e e) (w(l e)) (w(r e)).
Definition cones:={q:Q & {w:weights q & laws q w}}.
Context (f:Coeq l r->Join N Q)(node:forall v,f(coeq v)=ray(tag v))
 (edge:forall e,ap f (cglue e) @ node (r e) =node (l e) @ segment _ _ (wire_e e)).
Definition section (c:cones):forall x,f x=joinr c.1.
Proof.
 snapply Coeq_ind.
 - intro v. exact (node v @ radius c.1 (tag v) (c.2.1 v)).
 - intro e. refine (@transport_paths_Fl _ _ f _ _ _ _ _ @ _). apply moveR_Vp. symmetry.
   exact (concat_p_pp _ _ _ @ whiskerR (edge e) _ @ concat_pp_p _ _ _ @
     whiskerL _ (walk c.1 _ _ (wire_e e) _ _ (c.2.2 e))).
Defined.
Definition follows {x y:Q}(p:x=y)(v:N+Q)(a:chart x v)(b:chart y v):Type:=
 match v as k return chart x k->chart y k->Type with
 | inl _=>fun _ _=>Unit
 | inr _=>fun r s=>r @ p=s end a b.
Local Definition follow_refl (x:Q)(v:N+Q)(a b:chart x v):follows 1 v a b->a=b.
Proof. destruct v as [n|q];[intro;apply path_ishprop|]. intro h. exact ((concat_p1 a)^ @ h). Defined.
Definition change (one:IsTrunc 1 Q)(c e:cones)(p:c.1=e.1)(w:forall v,follows p (tag v) (c.2.1 v) (e.2.1 v)):
 forall z,section c z @ ap joinr p=section e z.
Proof.
 destruct c as [x [a i]],e as [y [b j]]. cbn in p,w. destruct p.
 assert (ab:a=b) by exact (path_forall _ _ (fun v=>follow_refl x (tag v) _ _ (w v))).
 destruct ab. assert (ij:i=j).
 { apply path_forall. intro k. apply (@path_ishprop _ (law_prop one x _ _ (wire_e k) _ _)). }
 destruct ij. intro z. apply concat_p1.
Defined.
End Graph.
End OuterConeContraction.
