From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells.
Require CapGluing CapGraphEdges.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapCellChart.


Section Collapse.
Context {S Q:Type} (X:S->Type) (i:forall s,Q->X s).
Definition cone : CapGluing.CapGluing.glued X i -> Join S Q :=
  @Pushout_rec _ _ _ (@snd S Q) (CapGluing.CapGluing.edge1 X i) _ joinr (fun x=>joinl x.1) (fun a=>(jglue (fst a) (snd a))^).
Local Definition cone_glue (s:S)(q:Q): ap cone (CapGluing.CapGluing.from_region X i s q) = (jglue s q)^ :=
  @Pushout_rec_beta_pglue _ _ _ (@snd S Q) (CapGluing.CapGluing.edge1 X i) _ joinr (fun x=>joinl x.1) (fun a=>(jglue (fst a) (snd a))^) (s,q).
Context (c:forall s,Contr (X s)).
Definition contract_glue (s:S)(q:Q) :
  ap (CapGluing.CapGluing.contract_caps X i c) (CapGluing.CapGluing.from_region X i s q) = (jglue s q)^.
Proof.
  pose (mid:=@equiv_pushout _ _ _ (@snd S Q) (CapGluing.CapGluing.edge1 X i) _ _ _ 
            (@snd S Q) (@fst S Q) equiv_idmap equiv_idmap (@equiv_sigma_contr S X c)
       (fun _=>1) (fun _=>1)).
  refine (ap_compose mid pushout_sym _ @ _). 
  pose (h:=@equiv_pushout_pglue _ _ _ (@snd S Q) (CapGluing.CapGluing.edge1 X i) _ _ _ (@snd S Q) (@fst S Q) 
    equiv_idmap equiv_idmap (@equiv_sigma_contr S X c) (fun _=>1) (fun _=>1) (s,q)).
  refine (ap (ap pushout_sym) (h @ concat_p1 _ @ concat_1p _) @ _).
  exact (@Pushout_rec_beta_pglue _ _ _ (@snd S Q) (@fst S Q) (Join S Q) joinr joinl (fun a=>(jglue (fst a) (snd a))^) (s,q)).
Defined.
Definition cone_equiv : IsEquiv cone.
Proof.
  refine (isequiv_homotopic (CapGluing.CapGluing.contract_caps X i c) _).
  snapply Pushout_ind; [reflexivity|reflexivity|].
  intros [s q]. refine (@transport_paths_FlFr _ _ (CapGluing.CapGluing.contract_caps X i c) cone _ _ _ _ @ _).
  apply moveR_Vp_p_inv, equiv_p1_1q. exact (contract_glue s q @ (cone_glue s q)^).
Defined.
End Collapse.
Section Attach.
Context {S Q:Type} (X:S->Type) (i:forall s,Q->X s) (A B:S->Type)
  (f:forall s,A s->X s)(g:forall s,A s->B s).
Local Notation ext := (CapGluing.CapGluing.extend_caps X i A B f g).
Local Notation reg := (CapGluing.CapGluing.region _ (CapGluing.CapGluing.inside X i A B f g)).
Local Notation ff := (functor_sigma idmap f).
Local Notation gg := (functor_sigma idmap g).
Local Notation assoc := (equiv_pushout_assoc (@snd S Q) (CapGluing.CapGluing.edge1 X i) ff gg).
Local Notation mid := (CapGraphEdges.CapGraphEdges.mid X i A B f g).
Definition extend_attach (s:S)(t:A s) :
  ap ext (pglue (s;t)) = ap (reg s) (pglue t).
Proof.
  refine (ap_compose assoc mid _ @ ap (ap mid)
   (@pushout_assoc_left_rec_beta_pgluelr _ _ _ _ _ (@snd S Q) (CapGluing.CapGluing.edge1 X i) ff gg _ _ _ _ _ _ (s;t)) @ _).
  pose (old:=pushr' (@snd S Q) (pushl' ff gg o CapGluing.CapGluing.edge1 X i)).
  pose (new:=pushr' (@snd S Q) (CapGluing.CapGluing.edge1 (CapGluing.CapGluing.expanded X A B f g) (CapGluing.CapGluing.inside X i A B f g))).
  refine ((ap_compose old mid (pglue (s;t)))^ @ ap_compose (Pushout.esp2 A X B f g) new _ @ _).
  refine (ap (ap new) (Pushout.esp2_beta_pglue A X B f g s t @ (ap_exist _ s _ _ (pglue t))^) @ _).
  exact (ap_compose (exist (CapGluing.CapGluing.expanded X A B f g) s) new (pglue t))^.
Defined.
Definition outer_cone : Pushout (CapGluing.CapGluing.attach X i A f) gg -> Join S Q :=
  @Pushout_rec _ _ _ (CapGluing.CapGluing.attach X i A f) gg _ (cone X i) (fun v=>joinl v.1) (fun _=>1).
Local Notation ci := (CapGluing.CapGluing.inside X i A B f g).
Local Notation ex := (CapGluing.CapGluing.expanded X A B f g).
Local Notation out := (cone ex ci o ext).
Local Definition outer_graph : out o pushl' (CapGluing.CapGluing.attach X i A f) gg == cone X i.
Proof.
  snapply Pushout_ind; [reflexivity|reflexivity|].
  intros [s q]. refine (@transport_paths_FlFr _ _ (out o pushl' (CapGluing.CapGluing.attach X i A f) gg) (cone X i) _ _ _ _ @ _).
  apply moveR_Vp_p_inv, equiv_p1_1q.
  pose (u:=CapGluing.CapGluing.from_region X i s q).
  refine (ap_compose (pushl' (CapGluing.CapGluing.attach X i A f) gg) out u @
     ap_compose ext (cone ex ci) _ @ ap (ap (cone ex ci)) (CapGraphEdges.CapGraphEdges.extend_outward X i A B f g s q) @ _).
  exact (cone_glue ex ci s q @ (cone_glue X i s q)^).
Defined.
Local Definition outer_faces : out == outer_cone.
Proof.
  snapply Pushout_ind; [exact outer_graph|reflexivity|].
  intros [s t]. refine (@transport_paths_FlFr _ _ out outer_cone _ _ _ _ @ _).
  apply moveR_Vp_p_inv, equiv_p1_1q.
  refine (ap_compose ext (cone ex ci) (pglue (s;t))
     @ ap (ap (cone ex ci)) (extend_attach s t) @ _).
  refine ((ap_compose (reg s) (cone ex ci) (pglue t))^ @ _).
  refine (ap_const (pglue' (f s) (g s) t) (joinl s) @ _).
  exact (@Pushout_rec_beta_pglue _ _ _ (CapGluing.CapGluing.attach X i A f) gg _ (cone X i) (fun v=>joinl v.1) (fun _=>1) (s;t))^.
Defined.
Definition outer_cone_equiv (c:forall s,Contr (ex s)) : IsEquiv outer_cone.
Proof.
  pose (ce:=@Build_Equiv _ _ (cone ex ci) (cone_equiv ex ci c)).
  exact (@isequiv_homotopic _ _ (ce oE ext) _ _ outer_faces).
Defined.
End Attach.
Section Chart.
Context {S V E:Type} (l r:E->V) (X D:S->Type) (a b:forall s,D s->V+X s).
Local Notation body := (CapGluing.CapGluing.Fcap l r X D a b).
Local Notation eqinc := (CapGluing.CapGluing.cap_equator l r X D a b).
Local Notation read := (CapGraphEdges.CapGraphEdges.read_graph l r X D a b).
Local Notation fc := (CapGluing.CapGluing.filtered_caps l r X D a b).
Local Notation filt := (CapGluing.CapGluing.filter_graph l r (CapGluing.CapGluing.global_a X D a) (CapGluing.CapGluing.global_b X D b)).
Local Definition read_equiv : IsEquiv read.
Proof.
  pose (H:=CapGraphEdges.CapGraphEdges.read_graph_beta l r X D a b).
  refine (isequiv_homotopic (fc^-1 oE filt) _).
  intro t. exact (ap fc^-1 (H t)^ @ eissect fc _).
Defined.
Context (F:S->Type)(bd:forall s,F s*Circle->CapGluing.CapGluing.unsorted_cap l r X D a b s).
Local Notation fb := (fun s z=>CapGluing.CapGluing.filter_graph l r (a s) (b s) (bd s z)).
Local Notation fstcircle := (fun s=>@fst (F s) Circle).
Local Notation globright := (functor_sigma idmap fstcircle).
Local Notation globleft := (fun z:{s:S & F s*Circle}%type=>CapGluing.CapGluing.include_cap_graph l r X D a b z.1 (bd z.1 z.2)).
Local Notation component := (CapGluing.CapGluing.attach body eqinc (fun s=>(F s*Circle)%type) fb).
Local Notation coll := (cone body eqinc).
Definition collapsed_graph := coll o read.
Definition collapse_cap (s:S)(x:CapGluing.CapGluing.unsorted_cap l r X D a b s):
  collapsed_graph (CapGluing.CapGluing.include_cap_graph l r X D a b s x) = joinl s :=
  ap coll (CapGraphEdges.CapGraphEdges.read_cap l r X D a b s x).
Definition attach_chart : CapGluing.CapGluing.raw_total l r X D a b F bd -> Join S (Coeq l r) :=
  @Pushout_rec _ _ _ globleft globright _ collapsed_graph (fun z=>joinl z.1)
    (fun w=>collapse_cap w.1 (bd w.1 w.2)).
Local Notation whole := (outer_cone body eqinc (fun s=>(F s*Circle)%type) F fb fstcircle).
Local Definition cmp : CapGluing.CapGluing.raw_total l r X D a b F bd <~> Pushout component globright :=
  @equiv_pushout _ _ _ globleft globright _ _ _ component globright equiv_idmap
     (@Build_Equiv _ _ read read_equiv) equiv_idmap (fun w=>CapGraphEdges.CapGraphEdges.read_cap l r X D a b w.1 (bd w.1 w.2)) (fun _=>1).
Local Definition chart_beta : whole o cmp == attach_chart.
Proof.
  snapply Pushout_ind; [reflexivity|reflexivity|].
  intros [s t]. refine (@transport_paths_FlFr _ _ (whole o cmp) attach_chart _ _ _ _ @ _).
  apply moveR_Vp_p_inv,equiv_p1_1q.
  pose (v:={|equiv_fun:=read;equiv_isequiv:=read_equiv|}).
  pose (g:=CapGraphEdges.CapGraphEdges.read_cap l r X D a b s (bd s t)).
  pose (k:=@equiv_pushout_pglue _ _ _ globleft globright _ _ _ component globright equiv_idmap v equiv_idmap
      (fun w=>CapGraphEdges.CapGraphEdges.read_cap l r X D a b w.1 (bd w.1 w.2)) (fun _=>1) (s;t)).
  refine (ap_compose cmp whole (pglue (s;t)) @ ap (ap whole) (k @ concat_p1 _) @ _).
  refine (ap_pp whole (ap (pushl' component globright) g) (pglue (s;t)) @ _).
  pose (h:=@Pushout_rec_beta_pglue _ _ _ component globright _ coll (fun v=>joinl v.1) (fun _=>1) (s;t)).
  refine (whiskerL _ h @ concat_p1 _ @ (ap_compose (pushl' component globright) whole g)^ @ _).
  exact (@Pushout_rec_beta_pglue _ _ _ globleft globright _ collapsed_graph (fun v=>joinl v.1)
     (fun w=>collapse_cap w.1 (bd w.1 w.2)) (s;t))^.
Defined.
Definition attach_chart_equiv (disk:forall s,Contr (CapGluing.CapGluing.raw_cap l r X D a b F bd s)) : IsEquiv attach_chart.
Proof.
  assert (c:forall s, Contr (CapGluing.CapGluing.expanded body _ _ fb fstcircle s)).
  { intro s. refine (contr_equiv' _ _ (Contr0:=disk s)).
    snapply (equiv_pushout equiv_idmap (CapGluing.CapGluing.filter_graph l r (a s) (b s)) equiv_idmap); reflexivity. }
  pose (e:=@Build_Equiv _ _ whole (outer_cone_equiv body eqinc _ _ fb fstcircle c)).
  exact (@isequiv_homotopic _ _ (e oE cmp) _ _ chart_beta).
Defined.
Definition vertex_ray (v:V+sig X) : Join S (Coeq l r) :=
  match v with inl u=>joinr (coeq u) | inr w=>joinl w.1 end.
Definition radial (s:S)(v:V+X s) :
  vertex_ray (CapGluing.CapGluing.number_seed X s v)=joinl s.
Proof. destruct v as [u|w]; [exact (jglue s (coeq u))^|reflexivity]. Defined.
Local Definition vertex_ray_beta (v:V+sig X): collapsed_graph (coeq v)=vertex_ray v.
Proof. destruct v as [u|[s w]]; reflexivity. Defined.
Local Definition side_beta (s:S)(v:V+X s) :
  ap coll (CapGraphEdges.CapGraphEdges.inward l r X D a b s v) = vertex_ray_beta (CapGluing.CapGluing.number_seed X s v) @ radial s v.
Proof. destruct v as [u|w]; [exact (cone_glue body eqinc s (coeq u) @ (concat_1p _)^)|reflexivity]. Defined.
Definition boundary_edge (e:E) :
  ap collapsed_graph (cglue (inl e))=ap (@joinr S (Coeq l r)) (cglue e).
Proof.
  refine (ap_compose read coll _ @ ap (ap coll)
    (@Coeq_rec_beta_cglue _ _ _ _ _ (CapGraphEdges.CapGraphEdges.read_vertex l r X D a b) (CapGraphEdges.CapGraphEdges.read_edge l r X D a b) (inl e)) @ _).
  exact (ap_compose (CapGluing.CapGluing.equator body eqinc) coll (cglue e))^.
Defined.
Definition cap_edge (s:S)(d:D s) :
  ap collapsed_graph (cglue (inr (s;d))) =
    (vertex_ray_beta (CapGluing.CapGluing.number_seed X s (a s d)) @ radial s (a s d)) @
      (vertex_ray_beta (CapGluing.CapGluing.number_seed X s (b s d)) @ radial s (b s d))^.
Proof.
  refine (ap_compose read coll _ @ ap (ap coll)
    (@Coeq_rec_beta_cglue _ _ _ _ _ (CapGraphEdges.CapGraphEdges.read_vertex l r X D a b) (CapGraphEdges.CapGraphEdges.read_edge l r X D a b) (inr (s;d))) @ _).
  pose (v:=CapGraphEdges.CapGraphEdges.inward l r X D a b s (a s d)). pose (w:=CapGraphEdges.CapGraphEdges.inward l r X D a b s (b s d)).
  pose (e:=CapGluing.CapGluing.edge_in l r (a s) (b s) (inr d)). pose (j:=ap (CapGluing.CapGluing.region body eqinc s) e).
  rewrite (ap_pp coll (v@j) w^),(ap_pp coll v j),(ap_V coll w).
  pose (h:=(ap_compose (CapGluing.CapGluing.region body eqinc s) coll e)^ @ ap_const e (@joinl S (Coeq l r) s)).
  rewrite h,concat_p1. exact (side_beta s (a s d) @@ ap inverse (side_beta s (b s d))).
Defined.
Definition face_glue (s:S)(t:F s)(z:Circle) :
  ap attach_chart (pglue (s;(t,z)))=collapse_cap s (bd s (t,z)) :=
  @Pushout_rec_beta_pglue _ _ _ globleft globright _ collapsed_graph (fun v=>joinl v.1)
    (fun w=>collapse_cap w.1 (bd w.1 w.2)) (s;(t,z)).
End Chart.
End CapCellChart.
