From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells.
Require CapGluing.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapGraphEdges.
Module G:=CapGluing.CapGluing.
Section Extension.
Context {S Q:Type} (X:S->Type) (i:forall s,Q->X s)
  (A B:S->Type) (f:forall s,A s->X s) (g:forall s,A s->B s).
Local Notation sig_p := (equiv_sigma_pushout A X B f g).
Local Notation ff := (functor_sigma idmap f).
Local Notation gg := (functor_sigma idmap g).
Local Notation src := (@snd S Q).
Local Notation target := (G.edge1 X i).
Local Notation src2 := (pushl' ff gg o target).
Local Notation tgt2 := (G.edge1 (G.expanded X A B f g) (G.inside X i A B f g)).
Local Definition mid : Pushout src src2 <~> Pushout src tgt2 :=
  @equiv_pushout _ _ _ src src2 _ _ _ src tgt2 equiv_idmap equiv_idmap sig_p^-1 (fun _=>1)
   (fun a=>match a with (s,q)=>idpath end).
Local Definition mid_glue (s:S)(q:Q) :
  ap mid^-1 (pglue (s,q)) = pglue' src src2 (s,q).
Proof.
  refine (@functor_coeq_beta_cglue _ _ _ _ _ _ _ _ _ _ _ _ (s,q) @ _).
  simpl.
  exact (concat_p1 _ @ concat_1p _).
Defined.
Definition extend_inward (s:S)(q:Q) :
  ap (G.extend_caps X i A B f g)^-1 (G.from_region _ (G.inside X i A B f g) s q)
    = ap (pushl' (G.attach X i A f) gg) (G.from_region X i s q).
Proof.
  pose (assoc:=equiv_pushout_assoc src target ff gg).
  refine (ap_compose mid^-1 assoc^-1 _ @ ap (ap assoc^-1) (mid_glue s q) @ _).
  exact (@pushout_assoc_right_rec_beta_pgluerl _ _ _ _ _ src target ff gg _ _ _ _ _ _ (s,q)).
Defined.
Definition extend_outward (s:S)(q:Q) :
  ap (G.extend_caps X i A B f g) (ap (pushl' (G.attach X i A f) gg) (G.from_region X i s q))
   = G.from_region _ (G.inside X i A B f g) s q.
Proof.
  pose (assoc:=equiv_pushout_assoc src target ff gg).
  refine (ap_compose assoc mid _ @ ap (ap mid)
    (@pushout_assoc_left_rec_beta_pgluell _ _ _ _ _ src target ff gg _ _ _ _ _ _ (s,q)) @ _).
  refine (@equiv_pushout_pglue _ _ _ src src2 _ _ _ src tgt2 equiv_idmap equiv_idmap sig_p^-1
    (fun _=>1) (fun a=>match a with (t,z)=>idpath end) (s,q) @ _).
  exact (concat_p1 _ @ concat_1p _).
Defined.
End Extension.

Section Graph.
Context {S V E:Type} (l r:E->V) (X D:S->Type) (a b:forall s,D s->V+X s).
Local Notation body := (G.Fcap l r X D a b).
Local Notation eqinc := (G.cap_equator l r X D a b).
Local Notation fc := (G.filtered_caps l r X D a b).
Local Notation gl := (G.raw_glue l r X D a b).
Local Notation align := (G.align l r X D a b).
Local Notation ca := (G.global_a X D a).
Local Notation cb := (G.global_b X D b).
Local Notation inc := (G.seed_gluing X).
Definition equator_side (s:S)(q:Coeq l r) : ap fc (G.from_region body eqinc s q) = 1.
Proof.
  refine (ap_compose gl^-1 align _ @ ap (ap align) (extend_inward _ _ _ _ _ _ s q) @ _).
  refine ((ap_compose (pushl' (G.attach (G.seed X) (G.initial X) (fun s=>(D s*Bool)%type) (G.raw_boundary l r X D a b)) (functor_sigma idmap (fun s=>@fst (D s) Bool))) align (G.from_region _ (G.initial X) s q))^ @ _).
  change (ap (pushl' (G.cell_left l r ca cb) (@fst (sig D) Bool) o inc)
     (G.from_region (G.seed X) (G.initial X) s q) = 1).
  rewrite (ap_compose inc (pushl' (G.cell_left l r ca cb) (@fst (sig D) Bool))).
  exact (ap (ap (pushl' (G.cell_left l r ca cb) (@fst (sig D) Bool))) (@Pushout_rec_beta_pglue _ _ _ (@snd S (Coeq l r)) (G.edge1 (G.seed X) (G.initial X)) _ inl (fun v=>G.number_seed X v.1 v.2) (fun _=>1) (s,q))).
Defined.
Local Notation glued_graph := (G.glued body eqinc).
Definition read_vertex (v:V+sig X) : glued_graph :=
  match v with inl n=>G.equator body eqinc (coeq n)
             | inr sx=>G.region body eqinc sx.1 (pushl (inr sx.2)) end.
Definition inward (s:S)(v:V+X s) :
  read_vertex (G.number_seed X s v)=G.region body eqinc s (G.vertex_in l r (a s) (b s) v).
Proof. destruct v as [n|x]; [exact (G.from_region body eqinc s (coeq n))|reflexivity]. Defined.
Definition read_edge (e:E+sig D) :
 read_vertex (G.start l ca e) = read_vertex (G.finish r cb e).
Proof.
  destruct e as [e|[s d]].
  - exact (ap (G.equator body eqinc) (cglue e)).
  - exact (inward s (a s d) @ ap (G.region body eqinc s) (G.edge_in l r (a s) (b s) (inr d))
             @ (inward s (b s d))^).
Defined.
Definition read_graph : G.unsorted l r X D a b->glued_graph :=
  Coeq_rec _ read_vertex read_edge.
Local Definition vertex_beta (v:V+sig X) :
  fc (read_vertex v) = G.vertex_in l r ca cb v.
Proof. destruct v as [x|[s t]];reflexivity. Defined.
Local Notation pleft := (pushl' (G.cell_left l r ca cb) (@fst (sig D) Bool)).
Definition inward_beta (s:S)(v:V+X s) :
  ap fc (inward s v) @ ap pleft (G.num_inc l r X s v)
    = vertex_beta (G.number_seed X s v).
Proof.
  destruct v as [n|x]. 
  - refine (concat_p1 _ @ equator_side s (coeq n)).
  - reflexivity.
Defined.
Local Notation filt := (G.filter_graph l r ca cb).
Local Definition locedge (s:S)(d:D s):
 ap (fc o G.region body eqinc s) (G.edge_in l r (a s) (b s) (inr d))
    @ ap pleft (G.num_inc l r X s (b s d))
  = ap pleft (G.num_inc l r X s (a s d)) @ G.edge_in l r ca cb (inr (s;d)).
Proof.
  pose (H:=G.cap_graph_beta l r X D a b s).
  pose (t:=G.edge_in l r (a s) (b s) (inr d)).
  refine (whiskerR (equiv_p1_1q^-1 (concat_Ap H t)) _ @ _).
  unfold t. cbn [G.edge_in]. rewrite ap_pp,ap_V,!G.extend_side.
  apply G.paths_cross.
Defined.
Local Definition replace_edge {Y:Type} {x u v y w z:Y}
 (i:x=u)(k:y=v)(p:u=w)(q:v=z)(e:u=v)(j:w=z)(a0:x=w)(b0:y=z)
 (m:e@q=p@j)(n:i@p=a0)(n':k@q=b0) : ((i@e)@k^)@b0=a0@j.
Proof. rewrite <- n, <- n'. destruct i,k,p,q. rewrite !concat_p1,!concat_1p. rewrite concat_p1,concat_1p in m. exact m. Defined.
Definition read_graph_beta : fc o read_graph == filt.
Proof.
  snapply Coeq_ind. 1:exact vertex_beta.
  intro e. refine (@transport_paths_FlFr _ _ (fc o read_graph) filt _ _ _ _ @ _).
  apply moveR_Vp_p_inv.
  rewrite (ap_compose read_graph fc).
  refine (whiskerR (ap (ap fc) (@Coeq_rec_beta_cglue _ _ _ _ _ read_vertex read_edge e)) _ @ _
    @ whiskerL _ (@Coeq_rec_beta_cglue _ _ _ _ _ _ (G.edge_in l r ca cb) e)^).
  destruct e as [e|[s d]].
  - apply equiv_p1_1q.
    exact (ap_compose (G.equator body eqinc) fc (cglue e))^.
  - cbn [read_edge].
    pose (a0:=inward s (a s d)). pose (b0:=inward s (b s d)).
    pose (leg:=ap (G.region body eqinc s) (G.edge_in l r (a s) (b s) (inr d))).
    rewrite (ap_pp fc (a0@leg) b0^), (ap_pp fc a0 leg), (ap_V fc b0).
    refine (replace_edge _ _ _ _ _ _ _ _
      (whiskerR (ap_compose (G.region body eqinc s) fc (G.edge_in l r (a s) (b s) (inr d)))^ _ @ locedge s d)
      (inward_beta s (a s d)) (inward_beta s (b s d))).
Defined.
Local Definition cap_emb (s:S) := G.region body eqinc s o G.filter_graph l r (a s) (b s).
Local Definition i_cap (s:S) := G.include_cap_graph l r X D a b s.
Definition read_cap (s:S) : read_graph o i_cap s == cap_emb s.
Proof.
  snapply Coeq_ind. 1:exact (inward s).
  intro e. refine (@transport_paths_FlFr _ _ (read_graph o i_cap s) (cap_emb s) _ _ _ _ @ _).
  apply moveR_Vp_p_inv.
  rewrite (ap_compose (i_cap s) read_graph),(ap_compose (G.filter_graph l r (a s) (b s)) (G.region body eqinc s)).
  pose (c:=@Coeq_rec_beta_cglue _ _ _ _ _ (fun v=>@coeq _ _ (G.start l ca) (G.finish r cb) (G.number_seed X s v)) (G.drawn_edge l r X D a b s) e).
  pose (t:=@Coeq_rec_beta_cglue _ _ _ _ _ _ (G.edge_in l r (a s) (b s)) e).
  refine (whiskerR (ap (ap read_graph) c) _ @ _ @ whiskerL _ (ap (ap (G.region body eqinc s)) t)^).
  destruct e as [e|d].
  - refine (whiskerR (@Coeq_rec_beta_cglue _ _ _ _ _ read_vertex read_edge (inl e)) _ @ _).
    pose (rad:=G.from_region body eqinc s).
    refine (concat_Ap rad (cglue e) @ _).
    apply whiskerL. exact (ap_compose (eqinc s) (G.region body eqinc s) (@cglue _ _ l r e)).
  - refine (whiskerR (@Coeq_rec_beta_cglue _ _ _ _ _ read_vertex read_edge (inr (s;d))) _ @ _).
    apply concat_pV_p.
Defined.
End Graph.
End CapGraphEdges.
