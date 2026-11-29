From HoTT Require Import Basics Types HSet.
From HoTT.Colimits Require Import Coeq.
Require Import FlagCells.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module FlagGraphRelabel.
Definition relabel {K P:FlagPresentation}(p:K=P):=equiv_path _ _ (ap FlagCells.flag_graph p).
Definition at_point {K P:FlagPresentation}(p:K=P)(v:flag_vertex K):
 relabel p (coeq v)=coeq(transport flag_vertex p v).
Proof. destruct p. reflexivity. Defined.
Local Definition cancel {A Z:Type}(set:IsHSet A)(draw:A->Z){x y u v:A}
 (g:draw x=draw y)(s:x=u)(t:y=v)(s':u=x)(t':v=y):
 g @ ap draw t=ap draw s @ (ap draw s' @ g @ ap draw t'^).
Proof.
 assert (k:s'=s^) by apply path_ishprop. assert (m:t'=t^) by apply path_ishprop.
 rewrite k,m. destruct s,t. cbn [ap inverse]. rewrite !concat_1p,!concat_p1. reflexivity.
Defined.
Section Identification.
Context {K P:FlagPresentation}(p:K=P)(hv:IsHSet (flag_vertex P))
 (v:flag_vertex K->flag_vertex P)(e:flag_edge K->flag_edge P)
 (vs:transport flag_vertex p==v)(es:transport flag_edge p==e)
 (s:v o flag_src K==flag_src P o e)(t:v o flag_tgt K==flag_tgt P o e).
Definition map:=functor_coeq e v s t.
Definition node (x:flag_vertex K):relabel p (coeq x)=map(coeq x):=
 at_point p x @ ap coeq (vs x).
Local Definition on_edge (k:flag_edge K):
 ap (relabel p) (cglue k) @ node (flag_tgt K k)=node(flag_src K k) @ ap map (cglue k).
Proof.
 unfold node,map. destruct p. cbn [at_point]. rewrite !concat_1p.
 rewrite (functor_coeq_beta_cglue e v s t k).
 refine (whiskerR (ap_idmap (cglue k)) _ @ _).
 generalize (s k) (t k). generalize (e k) (es k). intros w path ds dt. destruct path.
 exact (cancel hv coeq (cglue k) (vs _) (vs _) ds dt).
Defined.
Definition compares:relabel p==map.
Proof.
 snapply Coeq_ind;[exact node|]. intro k.
 refine (@transport_paths_FlFr _ _ (relabel p) map _ _ _ _ @ _).
 apply moveR_Vp_p_inv. exact (on_edge k).
Defined.
Definition at_vertex (v0:flag_vertex K):compares (coeq v0)=node v0:=1.
End Identification.
End FlagGraphRelabel.
