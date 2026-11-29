From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Pushout Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells.
Local Open Scope path_scope.
Module CapGluing.

(** Attach the two endpoints of each directed edge to the vertex set.
    Its third vertex, the center of the edge, can be removed again. *)
Section EdgeAttachment.
Context {E V:Type} (l r:E->V).
Local Definition tip (a:E*Bool) := if snd a then l (fst a) else r (fst a).
Local Definition mid := @fst E Bool.
Definition edge_attachment := Pushout tip mid.
Local Definition walk (e:E) : @pushl _ _ _ tip mid (l e) = pushl (r e) :=
 pglue' tip mid (e,true) @ (pglue' tip mid (e,false))^.
Local Definition into_attachment : Coeq l r -> edge_attachment :=
 Coeq_rec edge_attachment pushl walk.
Local Definition from_attachment : edge_attachment -> Coeq l r.
Proof.
 snapply Pushout_rec.
 - exact coeq.
 - exact (coeq o r).
 - intros [e []]; [exact (cglue e)|reflexivity].
Defined.
Local Definition from_walk (e:E) : ap from_attachment (walk e) = cglue e.
Proof.
 unfold walk, from_attachment. rewrite ap_pp, ap_V, !Pushout_rec_beta_pglue.
 exact (concat_p1 _).
Defined.
Local Definition edge_section : from_attachment o into_attachment == idmap.
Proof.
 snapply Coeq_ind. 1:reflexivity.
 intro e. refine (@transport_paths_FlFr _ _ (from_attachment o into_attachment) idmap _ _ _ _ @ _). apply moveR_Vp_p_inv. apply equiv_p1_1q.
 rewrite ap_idmap, (ap_compose into_attachment from_attachment).
 unfold into_attachment. rewrite Coeq_rec_beta_cglue. apply from_walk.
Defined.
Local Definition edge_retract : into_attachment o from_attachment == idmap.
Proof.
 snapply Pushout_ind.
 - reflexivity.
 - intro e. exact (pglue' tip mid (e,false)).
 - intros [e []]. all:refine (@transport_paths_FlFr _ _ (into_attachment o from_attachment) idmap _ _ _ _ @ _); apply moveR_Vp_p_inv.
   all:rewrite ap_idmap, concat_1p, (ap_compose from_attachment into_attachment).
   all:unfold from_attachment; rewrite Pushout_rec_beta_pglue.
   + refine (whiskerR (Coeq_rec_beta_cglue _ _ walk e) _ @ _). unfold walk.
     apply concat_pV_p.
   + apply concat_1p.
Defined.
Definition graph_as_attachment : Coeq l r <~> edge_attachment :=
 equiv_adjointify into_attachment from_attachment edge_retract edge_section.
End EdgeAttachment.

Section CapFamilies.
Context {S Q:Type} (X:S->Type) (i:forall s,Q->X s).
Local Definition edge0 : S*Q->Q := snd.
Local Definition edge1 (u:S*Q):sig X := (fst u;i (fst u) (snd u)).
Definition glued := Pushout edge0 edge1.
Definition region (s:S)(x:X s) : glued := pushr (s;x).
Definition equator (x:Q) : glued := pushl x.
Definition from_region (s:S)(q:Q) : equator q=region s (i s q) := pglue (s,q).
End CapFamilies.

(** Attaching new cells separately in each cap commutes with identifying
    the copies of the equator. This applies to cells of any dimension. *)
Section ExtendCaps.
Context {S Q:Type} (X:S->Type) (i:forall s,Q->X s)
 (A B:S->Type)(f:forall s,A s->X s)(g:forall s,A s->B s).
Local Definition expanded (s:S) := Pushout (f s) (g s).
Local Definition inside (s:S)(q:Q) : expanded s := pushl (i s q).
Local Definition attach (a:sig A):glued X i := region X i a.1 (f a.1 a.2).
Definition extend_caps : Pushout attach (functor_sigma idmap g) <~> glued expanded inside.
Proof.
 refine (_ oE equiv_pushout_assoc (@snd S Q) (edge1 X i) (functor_sigma idmap f) (functor_sigma idmap g)).
 snapply (equiv_pushout equiv_idmap equiv_idmap (equiv_sigma_pushout A X B f g)^-1).
 - reflexivity.
 - intros [s q]. reflexivity.
Defined.
End ExtendCaps.

Definition contract_caps {S Q:Type}(X:S->Type)(i:forall s,Q->X s)
 (c:forall s, Contr (X s)) : glued X i <~> Join S Q.
Proof.
 refine (pushout_sym oE _).
 snapply (equiv_pushout equiv_idmap equiv_idmap (@equiv_sigma_contr S X c)).
 all:reflexivity.
Defined.

Section Seeds.
Context {S Q:Type} (V:S->Type).
Local Definition seed (s:S):= (Q+V s)%type.
Local Definition initial (s:S):Q->seed s:=inl.
Local Definition number_seed (s:S)(v:seed s):Q+sig V :=
 match v with inl x=>inl x | inr w=>inr (s;w) end.
Local Definition seed_out : glued seed initial -> Q+sig V.
Proof. snapply Pushout_rec; [exact inl|intros [s v];exact (number_seed s v)|reflexivity]. Defined.
Local Definition seed_in : Q+sig V -> glued seed initial.
Proof. intros [q|[s v]]; [exact (equator seed initial q)|exact (region seed initial s (inr v))]. Defined.
Definition seed_gluing : glued seed initial <~> Q+sig V.
Proof.
 refine (equiv_adjointify seed_out seed_in _ _).
 - intros [q|[s v]];reflexivity.
 - snapply Pushout_ind.
   + reflexivity.
   + intros [s [q|v]]; [exact (from_region seed initial s q)|reflexivity].
   + intros [s q].
     refine (@transport_paths_FlFr _ _ (seed_in o seed_out) idmap _ _ _ _ @ _).
     apply moveR_Vp_p_inv. rewrite ap_idmap, concat_1p, (ap_compose seed_out seed_in).
     unfold seed_out. rewrite Pushout_rec_beta_pglue. apply concat_1p.
Defined.
End Seeds.

(** Present the equator graph first, then attach the remaining edges.
    This change of presentation computes on both vertices and edges. *)
Section FilterGraph.
Context {V E X D:Type}(l r:E->V)(a b:D->V+X).
Local Definition Q := Coeq l r.
Local Definition start (e:E+D):V+X :=
 match e with inl x=>inl (l x) | inr y=>a y end.
Local Definition finish (e:E+D):V+X :=
 match e with inl x=>inl (r x) | inr y=>b y end.
Definition union_graph := Coeq start finish.
Local Definition include_vertex : V+X->Q+X := functor_sum coeq idmap.
Local Definition endpoint := tip a b.
Local Definition cell_left := include_vertex o endpoint.
Local Definition right_end := @fst D Bool.
Definition filtered_graph := Pushout cell_left right_end.
Local Definition vertex_in (v:V+X):filtered_graph:=pushl (include_vertex v).
Local Definition boundary_vertex (v:V):filtered_graph:=pushl (inl (coeq v)).
Local Definition edge_in (e:E+D): vertex_in (start e)=vertex_in (finish e).
Proof.
 destruct e as [e|d].
 - exact (ap (pushl' cell_left right_end o inl) (cglue e)).
 - exact (pglue' cell_left right_end (d,true) @ (pglue' cell_left right_end (d,false))^).
Defined.
Local Definition into_filter : union_graph -> filtered_graph := Coeq_rec filtered_graph vertex_in edge_in.
Local Definition embed_equator : Q->union_graph :=
 @Coeq_rec _ _ l r union_graph (fun v=>@coeq _ _ start finish (inl v)) (fun e=>@cglue _ _ start finish (inl e)).
Local Definition restore_vertex (v:Q+X):union_graph :=
 match v with inl q=>embed_equator q | inr x=> coeq (inr x) end.
Local Definition restored (v:V+X): restore_vertex (include_vertex v)=coeq v.
Proof. destruct v;reflexivity. Defined.
Local Definition from_filter : filtered_graph->union_graph.
Proof.
 snapply Pushout_rec.
 - exact restore_vertex.
 - exact (coeq o b).
 - intros [d []]; [exact (restored (a d) @ @cglue _ _ start finish (inr d))| exact (restored (b d))].
Defined.
Local Definition restore_eq (q:Q):from_filter (pushl (inl q))=embed_equator q := idpath.
Local Definition equatorial_path (q:Q): into_filter (embed_equator q)=pushl (inl q).
Proof.
 revert q. snapply Coeq_ind. 1:reflexivity.
 intro e. refine (@transport_paths_FlFr _ _ (into_filter o embed_equator) (pushl' cell_left right_end o inl) _ _ _ _ @ _).
 apply moveR_Vp_p_inv, equiv_p1_1q.
 rewrite (ap_compose embed_equator into_filter).
 refine (ap (ap into_filter) (@Coeq_rec_beta_cglue _ _ l r union_graph (fun v=>@coeq _ _ start finish (inl v)) (fun e=>@cglue _ _ start finish (inl e)) e) @ _).
 exact (Coeq_rec_beta_cglue _ _ edge_in (inl e)).
Defined.
Local Definition filtered_refl (v:Q+X):into_filter (restore_vertex v)=pushl v.
Proof. destruct v as [q|x]; [exact (equatorial_path q)|reflexivity]. Defined.
Local Definition restored_refl (v:V+X): ap into_filter (restored v)=filtered_refl (include_vertex v).
Proof. destruct v;reflexivity. Defined.
Local Definition from_into : from_filter o into_filter == idmap.
Proof.
 snapply Coeq_ind. 1:exact restored.
 intro e. refine (@transport_paths_FlFr _ _ (from_filter o into_filter) idmap _ _ _ _ @ _).
 apply moveR_Vp_p_inv.
 rewrite ap_idmap, (ap_compose into_filter from_filter).
 rewrite (Coeq_rec_beta_cglue _ _ edge_in).
 destruct e as [e|d].
 - apply equiv_p1_1q.
   change (ap from_filter (ap (pushl' cell_left right_end o inl) (cglue e)) = @cglue _ _ start finish (inl e)).
   refine ((ap_compose (pushl' cell_left right_end o inl) from_filter (cglue e))^ @ _).
   exact (@Coeq_rec_beta_cglue _ _ l r union_graph (fun v=>@coeq _ _ start finish (inl v)) (fun e=>@cglue _ _ start finish (inl e)) e).
 - cbn [edge_in]. rewrite ap_pp, ap_V.
   unfold from_filter. rewrite !Pushout_rec_beta_pglue.
   apply concat_pV_p.
Defined.
Local Definition into_from : into_filter o from_filter == idmap.
Proof.
 snapply Pushout_ind.
 - exact filtered_refl.
 - intro d. exact (pglue' cell_left right_end (d,false)).
 - intros [d []]. all:refine (@transport_paths_FlFr _ _ (into_filter o from_filter) idmap _ _ _ _ @ _).
   all:apply moveR_Vp_p_inv; rewrite ap_idmap, (ap_compose from_filter into_filter).
   all: unfold from_filter; rewrite Pushout_rec_beta_pglue.
   + rewrite ap_pp. unfold into_filter at 2. rewrite (@Coeq_rec_beta_cglue _ _ start finish filtered_graph vertex_in edge_in (inr d)), restored_refl.
     change ((filtered_refl (include_vertex (a d)) @
       (pglue' cell_left right_end (d,true) @ (pglue' cell_left right_end (d,false))^))
       @ pglue' cell_left right_end (d,false) =
       filtered_refl (include_vertex (a d)) @ pglue' cell_left right_end (d,true)).
     rewrite concat_pp_p. apply whiskerL. apply concat_pV_p.
   + rewrite restored_refl. reflexivity.
Defined.
Definition filter_graph : union_graph <~> filtered_graph :=
 equiv_adjointify into_filter from_filter into_from from_into.
End FilterGraph.

Section FilteredCaps.
Context {S V E:Type} (l r:E->V) (X D:S->Type) (a b:forall s,D s->V+X s).
Local Definition G0 := Coeq l r.
Local Definition Vtot:=sig X.
Local Definition Dtot:=sig D.
Local Definition global_a (p:Dtot):V+Vtot := number_seed X p.1 (a p.1 p.2).
Local Definition global_b (p:Dtot):V+Vtot := number_seed X p.1 (b p.1 p.2).
Definition Fcap (s:S) := filtered_graph l r (a s) (b s).
Definition Fwhole := filtered_graph l r global_a global_b.
Definition cap_equator (s:S) (x:G0) : Fcap s := pushl (inl x).
Local Definition sig_pair : {s:S & D s*Bool}%type <~> Dtot*Bool.
Proof.
 snapply equiv_adjointify.
 - intros [s [d t]]. exact ((s;d),t).
 - intros [[s d] t]. exact (s;(d,t)).
 - intros [[s d] t];reflexivity.
 - intros [s [d t]];reflexivity.
Defined.
Local Definition raw_boundary (s:S) : D s * Bool -> seed (Q:=G0) X s :=
 cell_left l r (a s) (b s).
Local Definition raw_glue := extend_caps (seed (Q:=G0) X) (initial X)
  (fun s=>(D s * Bool)%type) D raw_boundary (fun s=> @fst (D s) Bool).
Local Definition num_inc (s:S) (z:V+X s):
 number_seed X s (include_vertex l r z) = include_vertex l r (number_seed X s z).
Proof. destruct z;reflexivity. Defined.
Local Definition raw_eq (d : {s:S & D s*Bool}%type):
 seed_gluing X (attach (seed (Q:=G0) X) (initial X) _ raw_boundary d)
 = cell_left l r global_a global_b (sig_pair d).
Proof. destruct d as [s [d []]]; apply num_inc. Defined.
Local Definition align := @equiv_pushout _ _ _
  (attach (seed (Q:=G0) X) (initial X) _ raw_boundary) (functor_sigma idmap (fun s=>@fst (D s) Bool)) _ _ _
  (cell_left l r global_a global_b) (@fst Dtot Bool) sig_pair (seed_gluing X) equiv_idmap raw_eq
  (fun p=>match p with (s;(d,t))=>idpath end).
Definition filtered_caps : glued Fcap cap_equator <~> Fwhole := align oE raw_glue^-1.

Local Definition filtered_cap_center (s:S) (d:D s):
 filtered_caps (region Fcap cap_equator s (pushr d))=pushr (s;d) := idpath.
Local Definition filtered_cap_node (s:S) (x:G0+X s):
 filtered_caps (region Fcap cap_equator s (pushl x))=pushl (number_seed X s x) := idpath.


Local Definition pooled := Pushout (functor_sigma idmap raw_boundary) (functor_sigma idmap (fun s=>@fst (D s) Bool)).
Local Definition sum_cap(s:S):Fcap s -> pooled :=
 Pushout_rec pooled (fun v=>pushl (s;v)) (fun d=>pushr (s;d))
 (fun z=>pglue (s;z)).
Local Definition raw_place := Pushout (attach (seed (Q:=G0) X) (initial X) _ raw_boundary)
 (functor_sigma idmap (fun s=>@fst (D s) Bool)).
Local Definition pool_out:pooled->raw_place :=
 Pushout_rec raw_place (fun v=>pushl (pushr v)) pushr (fun z=>pglue z).
Local Definition pool_beta (z:{s:S & D s*Bool}%type):
 ap pool_out (pglue z)=pglue z :=
 @Pushout_rec_beta_pglue _ _ _ (functor_sigma idmap raw_boundary) (functor_sigma idmap (fun s=>@fst (D s) Bool))
   raw_place (fun v=>pushl (pushr v)) pushr (fun z=>pglue z) z.
Local Definition rectangle (s:S) (h:Fcap s):
 raw_glue^-1 (region Fcap cap_equator s h) = pool_out (sum_cap s h) := idpath.

Local Definition labeled_side (s:S)(z:D s*Bool):Dtot*Bool := ((s;fst z),snd z).
Local Definition agree_side (s:S)(z:D s*Bool):
 number_seed X s (raw_boundary s z)=
   cell_left l r global_a global_b (labeled_side s z).
Proof. destruct z as [d []]; apply num_inc. Defined.
Local Definition extend_graph (s:S):Fcap s->Fwhole :=
 functor_pushout (labeled_side s) (number_seed X s) (exist D s) (agree_side s) (fun _=>1).
Local Definition cap_graph_beta (s:S): filtered_caps o region Fcap cap_equator s == extend_graph s.
Proof.
 snapply Pushout_ind; [reflexivity|reflexivity|].
 intro z. refine (@transport_paths_FlFr _ _ (filtered_caps o region Fcap cap_equator s) (extend_graph s) _ _ _ _ @ _).
 apply moveR_Vp_p_inv,equiv_p1_1q.
 change (ap (align o pool_out o sum_cap s) (pglue z)=ap (extend_graph s) (pglue z)).
 rewrite (ap_compose (sum_cap s) (align o pool_out)). unfold sum_cap. rewrite Pushout_rec_beta_pglue.
 rewrite (ap_compose pool_out align). rewrite (pool_beta (s;z)).
 pose (w:=@equiv_pushout_pglue _ _ _
  (attach (seed (Q:=G0) X) (initial X) _ raw_boundary) (functor_sigma idmap (fun s=>@fst (D s) Bool)) _ _ _
  (cell_left l r global_a global_b) (@fst Dtot Bool) sig_pair (seed_gluing X) equiv_idmap raw_eq
  (fun p=>match p with (s;(d,t))=>idpath end) (s;z)).
 refine (w @ _). unfold extend_graph. refine (_ @ (functor_pushout_beta_pglue (l:=exist D s) (g:=@fst (D s) Bool) (p:=agree_side s) (q:=fun _=>1) z)^).
 destruct z as [d []];reflexivity.
Defined.

Local Definition unsorted_cap (s:S) := union_graph l r (a s) (b s).
Local Definition unsorted := union_graph l r global_a global_b.
Local Definition subedge s (e:E + D s):E + Dtot :=
 match e with inl x=>inl x | inr d=>inr (s;d) end.
Local Definition drawn_edge (s:S) (e:E + D s):
 @coeq _ _ (start l global_a) (finish r global_b) (number_seed X s (start l (a s) e))
 = coeq (number_seed X s (finish r (b s) e)).
Proof. destruct e as [e|d]; [exact (@cglue _ _ (start l global_a) (finish r global_b) (inl e))
 |exact (@cglue _ _ (start l global_a) (finish r global_b) (inr (s;d)))]. Defined.
Definition include_cap_graph (s:S):unsorted_cap s->unsorted :=
 Coeq_rec unsorted (fun z=>coeq (number_seed X s z)) (drawn_edge s).
Local Definition extend_side (s:S) (z:D s*Bool):
 ap (extend_graph s) (pglue z) = ap pushl (agree_side s z) @ pglue (labeled_side s z).
Proof.
 refine (functor_pushout_beta_pglue (l:=exist D s) (g:=@fst (D s) Bool)
 (p:=agree_side s) (q:=fun _=>1) z @ _). apply concat_p1.
Defined.
Local Definition paths_cross {Y:Type}{x y z x' y':Y}(p:x=x')(q:y=y')(a':x'=z)(b':y'=z):
 ((p@a') @ (q@b')^) @ q = p @ (a'@b'^).
Proof. destruct p,q,a',b'. reflexivity. Defined.
Local Definition sort_commutes (s:S) :
 extend_graph s o filter_graph l r (a s) (b s)
 == filter_graph l r global_a global_b o include_cap_graph s.
Proof.
 snapply Coeq_ind.
 - intro v. exact (ap (@pushl _ _ _ (cell_left l r global_a global_b) (@fst Dtot Bool)) (num_inc s v)).
 - intro z. refine (@transport_paths_FlFr _ _ (extend_graph s o filter_graph l r (a s) (b s))
    (filter_graph l r global_a global_b o include_cap_graph s) _ _ _ _ @ _).
   apply moveR_Vp_p_inv.
   rewrite (ap_compose (filter_graph l r (a s) (b s)) (extend_graph s)),
      (ap_compose (include_cap_graph s) (filter_graph l r global_a global_b)).
   pose (h1:=@Coeq_rec_beta_cglue _ _ _ _ _ _ (edge_in l r (a s) (b s)) z).
   pose (h2:=@Coeq_rec_beta_cglue _ _ (start l (a s)) (finish r (b s)) unsorted
    (fun v=>@coeq _ _ (start l global_a) (finish r global_b) (number_seed X s v)) (drawn_edge s) z).
   refine (whiskerR (ap (ap (extend_graph s)) h1) _ @ _ @ whiskerL _ (ap (ap (filter_graph l r global_a global_b)) h2)^). destruct z as [e|d].
   + apply equiv_p1_1q.
     refine ((ap_compose (pushl' (raw_boundary s) (@fst (D s) Bool) o inl) (extend_graph s) (@cglue _ _ l r e))^ @ _).
     exact (@Coeq_rec_beta_cglue _ _ _ _ _ _ (edge_in l r global_a global_b) (inl e))^.
   + cbn [edge_in drawn_edge].
     rewrite ap_pp, ap_V, !extend_side.
     refine (_ @ whiskerL _ (@Coeq_rec_beta_cglue _ _ _ _ _ _ (edge_in l r global_a global_b) (inr (s;d)))^).
     apply paths_cross.
Defined.
Definition sorted_cap_graph (s:S)(x:unsorted_cap s):
 filtered_caps (region Fcap cap_equator s (filter_graph l r (a s) (b s) x)) =
 filter_graph l r global_a global_b (include_cap_graph s x) :=
 cap_graph_beta s _ @ sort_commutes s x.
Section Faces.
Context (F:S->Type)(boundary:forall s,F s*Circle->Fcap s).
Definition closed (s:S):=Pushout (boundary s) (@fst (F s) Circle).
Definition in_closed (s:S)(z:G0):closed s:= pushl (cap_equator s z).
Local Definition world_boundary (t:{s:S & F s*Circle}%type):Fwhole :=
 filtered_caps (region Fcap cap_equator t.1 (boundary t.1 t.2)).
Definition assembled := Pushout world_boundary (functor_sigma idmap (fun s=>@fst (F s) Circle)).
Definition cap_decomposition : assembled <~> glued closed in_closed.
Proof.
 refine (extend_caps Fcap cap_equator _ _ boundary (fun s=>@fst (F s) Circle) oE _).
 snapply (equiv_pushout equiv_idmap filtered_caps^-1 equiv_idmap).
 - exact (fun v=>eissect filtered_caps _).
 - reflexivity.
Defined.
Definition polar_chart (disks:forall s,Contr (closed s)) : assembled <~> Join S G0 :=
 contract_caps closed in_closed disks oE cap_decomposition.
End Faces.

Section RawFaces.
Context (F:S->Type)(bd:forall s,F s*Circle -> unsorted_cap s).
Definition raw_cap (s:S):=Pushout (bd s) (@fst (F s) Circle).
Definition raw_total := Pushout
 (fun t:{s:S & F s*Circle}%type=>include_cap_graph t.1 (bd t.1 t.2))
 (functor_sigma idmap (fun s=>@fst (F s) Circle)).
Definition raw_polar_chart (disks:forall s,Contr (raw_cap s)):raw_total <~> Join S G0.
Proof.
 pose (boundary:=fun s (z:F s*Circle)=>filter_graph l r (a s) (b s) (bd s z)).
 refine (polar_chart F boundary _ oE _).
 - intro s. refine (contr_equiv' _ _ (Contr0:=disks s)).
   snapply (equiv_pushout equiv_idmap (filter_graph l r (a s) (b s)) equiv_idmap). all:reflexivity.
 - snapply (equiv_pushout equiv_idmap (filter_graph l r global_a global_b) equiv_idmap).
   + intros [s t]. exact (sorted_cap_graph s (bd s t))^.
   + reflexivity.
Defined.
End RawFaces.

Section SplitFlags.
Context (F:S->Type)(edge0 edge1' edge2:forall s,F s->E+D s)
 (p01:forall s t,start l (a s) (edge0 s t)=start l (a s) (edge2 s t))
 (p12:forall s t,finish r (b s) (edge0 s t)=start l (a s) (edge1' s t))
 (p23:forall s t,finish r (b s) (edge1' s t)=finish r (b s) (edge2 s t)).
Definition cap_presentation (s:S) := Build_FlagPresentation _ _ (start l (a s)) (finish r (b s))
 (F s) (edge0 s) (edge1' s) (edge2 s) (p01 s) (p12 s) (p23 s).
Local Definition begin_comm (s:S)(e:E+D s):
 start l global_a (subedge s e)=number_seed X s (start l (a s) e).
Proof. destruct e;reflexivity. Defined.
Local Definition end_comm (s:S)(e:E+D s):
 finish r global_b (subedge s e)=number_seed X s (finish r (b s) e).
Proof. destruct e;reflexivity. Defined.
Definition total_presentation := Build_FlagPresentation _ _ (start l global_a) (finish r global_b)
 (sig F) (fun z=>subedge z.1 (edge0 z.1 z.2)) (fun z=>subedge z.1 (edge1' z.1 z.2))
 (fun z=>subedge z.1 (edge2 z.1 z.2))
 (fun z=>begin_comm z.1 _ @ ap (number_seed X z.1) (p01 z.1 z.2) @ (begin_comm z.1 _)^)
 (fun z=>end_comm z.1 _ @ ap (number_seed X z.1) (p12 z.1 z.2) @ (begin_comm z.1 _)^)
 (fun z=>end_comm z.1 _ @ ap (number_seed X z.1) (p23 z.1 z.2) @ (end_comm z.1 _)^).
Local Definition cap_boundary (s:S):F s*Circle->unsorted_cap s:=
 FlagCells.boundary_loop (cap_presentation s).
Local Definition boundary_edge (s:S)(e:E+D s):ap (include_cap_graph s) (cglue e)=drawn_edge s e :=
 @Coeq_rec_beta_cglue _ _ (start l (a s)) (finish r (b s)) unsorted
  (fun v=>@coeq _ _ (start l global_a) (finish r global_b) (number_seed X s v)) (drawn_edge s) e.
Local Definition boundary_vertex_path (s:S) {u v:V+X s} (p:u=v):
 ap (include_cap_graph s) (ap coeq p)=ap coeq (ap (number_seed X s) p).
Proof. destruct p;reflexivity. Defined.
Local Definition base_adjust (s:S)(e:E+D s) :=
 ap (@coeq _ _ (start l global_a) (finish r global_b)) (begin_comm s e).
Local Definition boundary_strip (s:S)(i j k:E+D s)
 (u:start l (a s) i=start l (a s) k)(v:finish r (b s) i=start l (a s) j)
 (w:finish r (b s) j=finish r (b s) k):
 base_adjust s i @ ap (include_cap_graph s) (cglue i @ ap coeq v @ cglue j @ ap coeq w @ (cglue k)^ @ (ap coeq u)^)
 =
 ((@cglue _ _ (start l global_a) (finish r global_b) (subedge s i)) @
    ap coeq (end_comm s i @ ap (number_seed X s) v @ (begin_comm s j)^) @
    cglue (subedge s j) @ ap coeq (end_comm s j @ ap (number_seed X s) w @ (end_comm s k)^) @
    (cglue (subedge s k))^ @ (ap coeq (begin_comm s i @ ap (number_seed X s) u @ (begin_comm s k)^))^)
 @ base_adjust s i.
Proof.
 rewrite !ap_pp, !ap_V, !boundary_edge, !boundary_vertex_path.
 destruct i,j,k; cbn [begin_comm end_comm base_adjust subedge drawn_edge];
 rewrite !concat_p1, !concat_1p;reflexivity.
Defined.
Local Definition boundary_image (s:S)(t:F s)(z:Circle):
 FlagCells.boundary_loop total_presentation ((s;t),z)=include_cap_graph s (cap_boundary s (t,z)).
Proof.
 revert z. snapply Circle_ind.
 - exact (base_adjust s (edge0 s t)).
 - refine (@transport_paths_FlFr _ _ (fun z=>FlagCells.boundary_loop total_presentation ((s;t),z))
     (fun z=>include_cap_graph s (cap_boundary s (t,z))) _ _ _ _ @ _).
   apply moveR_Vp_p_inv. symmetry.
   unfold cap_boundary, FlagCells.boundary_loop.
   rewrite (ap_compose (Circle_rec _ _ (FlagCells.flag_word (cap_presentation s) t)) (include_cap_graph s)).
   rewrite !Circle_rec_beta_loop. refine (boundary_strip s _ _ _ (p01 s t) (p12 s t) (p23 s t) @ _).
   exact (whiskerR (Circle_rec_beta_loop _ _ (FlagCells.flag_word total_presentation (s;t)))^ _).
Defined.
Local Definition disks_and_circles : ((sig F)*Circle)%type <~> {s:S & F s*Circle}%type.
Proof.
 snapply equiv_adjointify.
 - intros [[s t] z];exact (s;(t,z)).
 - intros [s [t z]];exact ((s;t),z).
 - intros [s [t z]];reflexivity.
 - intros [[s t] z];reflexivity.
Defined.
Definition split_flag_chart
 (disks:forall s,Contr (flag_realization (cap_presentation s))) :
 flag_realization total_presentation <~> Join S G0.
Proof.
 refine (raw_polar_chart F cap_boundary disks oE _).
 snapply (equiv_pushout disks_and_circles equiv_idmap equiv_idmap).
 - intros [[s t] z]. exact (boundary_image s t z).
 - intros [[s t] z];reflexivity.
Defined.
Definition split_chart_pole (disks:forall s,Contr (flag_realization (cap_presentation s))) (s:S)(x:X s):
 split_flag_chart disks (@pushl _ _ _ (FlagCells.boundary_loop total_presentation)
  (@fst (sig F) Circle) (coeq (inr (s;x)))) = joinl s.
Proof. reflexivity. Defined.
End SplitFlags.
End FilteredCaps.
End CapGluing.
