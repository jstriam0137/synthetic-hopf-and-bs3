From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Coeq.
Require Import OrbitDimension BoundaryCochains.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module GraphCochains.
Local Definition const_family {X Z:Type} (Q:X->Type){x y:X}(p:x=y)(z:Z):
 transport (fun a=>Q a->Z) p (fun _=>z)=(fun _=>z).
Proof. destruct p. reflexivity. Defined.
Section Graph.
Context `{Univalence} {I:Type}(E V:I->Type)(s t:forall i,E i->V i)
 (Q:forall i,Coeq (s i) (t i)->Type)(Z:pType).
Local Definition R i (x:Coeq (s i) (t i)):=Q i x->Z.
Definition edges:=forall i e,Q i (coeq (t i e))->loops Z.
Definition graph:= {i:I & {x:Coeq (s i)(t i) & Q i x}}.
Definition vertices:= {i:I & {x:V i & Q i (coeq x)}}.
Local Definition node_forms:=forall i (v:V i),R i (coeq v).
Local Definition edge_forms (n:node_forms):=forall i e,
 transport (R i) (cglue e) (n i (s i e)) = n i (t i e).
Local Definition build (n:node_forms)(e:edge_forms n)(x:graph):Z :=
 Coeq_ind (R x.1) (n x.1) (e x.1) x.2.1 x.2.2.
Local Definition zero:node_forms:=fun _ _ _=>point Z.
Local Definition terms (c:edges):edge_forms zero :=
 fun i e=>const_family (Q i) (cglue e) (point Z) @ path_forall _ _ (c i e).
Definition realize (c:edges):graph->Z :=build zero (terms c).
Local Definition at_zero (q:edge_forms zero):{w:edges & terms w=q}.
Proof.
 exists (fun i e=>apD10 ((const_family (Q i) (cglue e) (point Z))^ @ q i e)).
 apply path_forall. intro i. apply path_forall. intro e.
 unfold terms. rewrite eta_path_forall. apply concat_p_Vp.
Defined.
Local Definition normalized (n:node_forms)(q:edge_forms n)(p:zero = n):{w:edges & realize w=build n q}.
Proof.
 destruct p. destruct (at_zero q) as [w b]. exists w. exact (ap (build zero) b).
Defined.
Definition complete (dimension:dimension_at_most 1 vertices)(conn:IsConnected (Tr 1) Z)(h:graph->Z):
 merely {w:edges & realize w=h}.
Proof.
 pose (u:=fun i x (v:Q i x)=>h (i;(x;v))).
 pose (n:=fun i v => u i (coeq v)).
 pose (q:=fun i e=>apD (u i) (cglue e)).
 pose proof (BoundaryCochains.dimension_null 1 vertices dimension Z conn (fun v=>h (v.1;(coeq v.2.1;v.2.2)))) as z.
 strip_truncations.
 assert (p:zero = n) by (apply path_forall;intro i;apply path_forall;intro v;apply path_forall;intro b; exact (apD10 z (i;(v;b)))).
 destruct (normalized n q p) as [w u']. apply tr. exists w. refine (u' @ _).
 apply path_forall. intros [i [x b]]. exact (apD10 ((Coeq_ind_eta_homotopic (u i) x)^) b).
Defined.
End Graph.
End GraphCochains.
