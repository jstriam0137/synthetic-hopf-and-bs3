From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require OuterConeContraction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ConeBoundaryRestriction.
Local Notation section := OuterConeContraction.OuterConeContraction.section.
Local Notation wire := OuterConeContraction.OuterConeContraction.wire.
Local Notation segment := OuterConeContraction.OuterConeContraction.segment.
Local Notation ray := OuterConeContraction.OuterConeContraction.ray.
Local Notation cones := OuterConeContraction.OuterConeContraction.cones.
Local Notation radius := OuterConeContraction.OuterConeContraction.radius.
Local Notation walk := OuterConeContraction.OuterConeContraction.walk.

Section Algebra.
Context {S B Y:Type}(g:S->B)(f:B->Y).
Definition whisker_edge {x y:S}(p:x=y)(q:g x=g y)(k:ap g p=q)
 {a b:Y}(u:f(g x)=a)(v:f(g y)=b)(s:a=b)
 (e:ap f q @ v = u @ s) : ap (f o g) p @ v = u @ s
 := whiskerR (ap_compose g f p @ ap (ap f) k) v @ e.
Definition edge_path {A:Type}(F:A->Y){x y:A}(p:x=y)
 {a b t:Y}(u:F x=a)(v:F y=b)(s:a=b)(a0:a=t)(a1:b=t)
 (e:ap F p @ v = u @ s)(w:s @ a1=a0):
 transport (fun z=>F z=t) p (u @ a0) = v @ a1.
Proof.
 refine (@transport_paths_Fl _ _ F _ _ _ _ _ @ _).
 apply moveR_Vp. symmetry.
 exact (concat_p_pp _ _ _ @ whiskerR e _ @ concat_pp_p _ _ _ @ whiskerL _ w).
Defined.

Definition pull_step {x y:S}(p:x=y)(q:g x=g y)(k:ap g p=q)
 {a b t:Y}(u:f(g x)=a)(v:f(g y)=b)(s:a=b)(a0:a=t)(a1:b=t)
 (e:ap f q @ v = u @ s)(w:s @ a1=a0):
 transport_compose_path_ap (fun z=>f z=t) g k (u @ a0) @ edge_path f q u v s a0 a1 e w
 =edge_path (f o g) p u v s a0 a1 (whisker_edge p q k u v s e) w.
Proof.
 destruct k. destruct p. destruct u, v, a0. refine (concat_1p _ @ _). apply (ap (fun ee=>edge_path (f o g) 1 1 1 s 1 a1 ee w)). symmetry. exact (concat_1p e).
Defined.
End Algebra.
Definition apD_over {S B}(g:S->B)(P:B->Type)(h:forall z,P z)
 {x y:S}(p:x=y)(q:g x=g y)(k:ap g p=q):
 apD (h o g) p=transport_compose_path_ap P g k (h (g x)) @ apD h q.
Proof. destruct k,p. reflexivity. Defined.

Section Graph.
Context `{Funext}{N Q V E:Type}(l r:E->V)(tag:V->N+Q)
 (wire_e:forall e,wire (tag(l e)) (tag(r e)))
 (f:Coeq l r -> Join N Q)(node:forall v,f(coeq v)=ray(tag v))
 (edge:forall e,ap f (cglue e) @ node(r e)=node(l e) @ segment _ _ (wire_e e))
 (c:cones l r tag wire_e).
Let whole:=section l r tag wire_e f node edge c.
Definition section_beta (e:E):
 apD whole (cglue e)
 = edge_path f (cglue e) (node(l e)) (node(r e)) _
     (radius c.1 _ (c.2.1 (l e))) (radius c.1 _ (c.2.1 (r e)))
     (edge e) (walk c.1 _ _ (wire_e e) _ _ (c.2.2 e)).
Proof. unfold whole, section. exact (Coeq_ind_beta_cglue _ _ _ e). Defined.

Context (M:V->Type)(D:E->Type)(lm:forall e,D e->M(l e))(rm:forall e,D e->M(r e)).
Definition left (a:sig D):sig M:=(l a.1;lm a.1 a.2).
Definition right (a:sig D):sig M:=(r a.1;rm a.1 a.2).
Definition forget:Coeq left right->Coeq l r
 := @Coeq_rec _ _ left right (Coeq l r) (fun v=>@coeq _ _ l r v.1) (fun e=>@cglue _ _ l r e.1).
Definition restricted_cone:cones left right (fun v=>tag v.1) (fun e=>wire_e e.1)
 := (c.1; ((fun v=>c.2.1 v.1); (fun e=>c.2.2 e.1))).
Definition restricted_edge (e:sig D):
 ap (f o forget) (cglue e) @ node(r e.1)=node(l e.1) @ segment _ _ (wire_e e.1)
 := whisker_edge forget f (cglue e) (cglue e.1)
    (Coeq_rec_beta_cglue _ _ _ e) (node(l e.1)) (node(r e.1)) _ (edge e.1).
Definition restricted:=section left right (fun v=>tag v.1) (fun e=>wire_e e.1)
 (f o forget) (fun v=>node v.1) restricted_edge restricted_cone.
Definition pull_beta (e:sig D):
 apD (whole o forget) (cglue e)
 = edge_path (f o forget) (cglue e) (node(l e.1)) (node(r e.1)) _
     (radius c.1 _ (c.2.1 (l e.1))) (radius c.1 _ (c.2.1 (r e.1)))
     (restricted_edge e) (walk c.1 _ _ (wire_e e.1) _ _ (c.2.2 e.1)).
Proof.
 refine (apD_over forget _ whole (cglue e) (cglue e.1) (Coeq_rec_beta_cglue _ _ _ e) @ _).
 refine (whiskerL _ (section_beta e.1) @ _).
 exact (pull_step forget f (cglue e) (cglue e.1) (Coeq_rec_beta_cglue _ _ _ e) (node(l e.1)) (node(r e.1)) _ _ _ (edge e.1) _).
Defined.
Definition restriction:whole o forget=restricted.
Proof.
 refine (Coeq_ind_eta (whole o forget) @ _).
 apply (ap (fun d=>Coeq_ind _ (fun v=>whole (forget (coeq v))) d)).
 apply path_forall. exact pull_beta.
Defined.
End Graph.
End ConeBoundaryRestriction.
