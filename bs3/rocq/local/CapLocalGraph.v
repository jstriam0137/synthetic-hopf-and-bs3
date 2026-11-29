From HoTT Require Import Basics Types Truncations HFiber.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Homotopy Require Import Join.
Require CapGluing CapGraphEdges CapRestriction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

(** Lifting the angular vertices and darts of a subgraph is enough
    to lift the complete radial contraction in one closed cap. *)
Module CapLocalGraph.
Local Notation glued := CapGluing.CapGluing.glued.
Local Notation seam := CapGluing.CapGluing.from_region.
Local Notation reg := CapGluing.CapGluing.region.
Local Notation equator := CapGluing.CapGluing.equator.
Section Mark.
Context {S V E:Type} (l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s)(s:S)
 (Q:Type)(k:Q->Coeq l r).
Local Notation B := (CapGluing.CapGluing.Fcap l r X D a b).
Local Notation c := (CapGluing.CapGluing.cap_equator l r X D a b).
Local Notation body := (fun _:Unit=>B s).
Local Notation rim := (fun _:Unit=>c s o k).
Local Notation local := (glued body rim).
Local Notation start := (CapGluing.CapGluing.start l (a s)).
Local Notation finish := (CapGluing.CapGluing.finish r (b s)).
Local Notation node_in := (CapGluing.CapGluing.vertex_in l r (a s) (b s)).
Local Notation edge_in := (CapGluing.CapGluing.edge_in l r (a s) (b s)).
Definition mark (z:V+X s):Type := match z with inl t=>hfiber k (coeq t) | inr _=>Unit end.
Definition node := sig mark.
Definition witness (e:E+D s)(u:mark (start e))(v:mark (finish e)):Type.
Proof.
  destruct e as [e|d]; [exact {p:u.1=v.1 & ap k p @ v.2=u.2 @ cglue e}|exact Unit].
Defined.
Definition dart := {e:E+D s & {u:mark (start e) & {v:mark (finish e) & witness e u v}}}.
Definition source (z:dart):node := (start z.1;z.2.1).
Definition target (z:dart):node := (finish z.1;z.2.2.1).
Definition graph := Coeq source target.
Definition erase : graph->CapGluing.CapGluing.unsorted_cap l r X D a b s :=
 @Coeq_rec _ _ source target _ (fun z=>@coeq _ _ start finish z.1)
 (fun e=>@cglue _ _ start finish e.1).
Definition vertex (z:node):local.
Proof. destruct z as [[u|x] m]; [exact (equator body rim m.1)|exact (reg body rim tt (node_in (inr x)))]. Defined.
Definition radial_vertex (z:node):vertex z=reg body rim tt (node_in z.1).
Proof.
  destruct z as [[u|x] m]; [exact (seam body rim tt m.1 @ ap (reg body rim tt o c s) m.2)|reflexivity].
Defined.
Definition draw_dart (z:dart):vertex (source z)=vertex (target z).
Proof.
  destruct z as [[e|d] [u [v h]]].
  - exact (ap (equator body rim) h.1).
  - exact (radial_vertex (a s d;u) @ ap (reg body rim tt) (edge_in (inr d)) @ (radial_vertex (b s d;v))^).
Defined.
Definition lift_graph : graph->local := Coeq_rec local vertex draw_dart.
Definition body_edge (e:dart) := edge_in e.1.
Definition in_body : graph->B s := @Coeq_rec _ _ source target (B s) (fun z:node=>node_in z.1) body_edge.
Definition confine (z:graph):lift_graph z=reg body rim tt (in_body z).
Proof.
  revert z. snapply Coeq_ind. 1:exact radial_vertex.
  intro e. refine (@transport_paths_FlFr _ _ lift_graph (reg body rim tt o in_body) _ _ _ _ @ _).
  apply moveR_Vp_p_inv. rewrite (ap_compose in_body (reg body rim tt)).
  refine (whiskerR (@Coeq_rec_beta_cglue _ _ source target _ vertex draw_dart e) _ @ _ 
    @ whiskerL _ (ap (ap (reg body rim tt)) (@Coeq_rec_beta_cglue _ _ source target _ (fun z:node=>node_in z.1) body_edge e))^).
  destruct e as [[e|d] [u [v h]]].
  - destruct u as [u pu],v as [v pv],h as [h wh].
    pose (m:=seam body rim tt).
    pose (f:=reg body rim tt o c s).
    change (ap (equator body rim) h @ (m v @ ap f pv) =
      (m u @ ap f pu) @ ap (reg body rim tt) (edge_in (inl e))).
    refine ((concat_pp_p _ _ _)^ @ whiskerR (concat_Ap m h) _ @ concat_pp_p _ _ _ @ _).
    refine (whiskerL _ ((ap_compose k f h) @@ 1) @ _).
    refine (whiskerL _ ((ap_pp f _ _)^ @ ap (ap f) wh @ ap_pp f _ _) @ _).
    refine ((concat_pp_p _ _ _)^ @ whiskerL _ (ap_compose (c s) (reg body rim tt) (cglue e))).
  - apply concat_pV_p.
Defined.
Local Notation filter := (CapGluing.CapGluing.filter_graph l r (a s) (b s)).
Definition in_body_agrees : in_body == filter o erase.
Proof.
  snapply Coeq_ind; [reflexivity|]. intro e.
  refine (@transport_paths_FlFr _ _ in_body (filter o erase) _ _ _ _ @ _).
  apply moveR_Vp_p_inv, equiv_p1_1q.
  refine (@Coeq_rec_beta_cglue _ _ source target _ (fun z:node=>node_in z.1) body_edge e @ _).
  refine (_ @ (ap_compose erase filter (cglue e))^).
  refine (_ @ (ap (ap filter) (@Coeq_rec_beta_cglue _ _ source target _
     (fun z:node=>@coeq _ _ start finish z.1) (fun e:dart=>@cglue _ _ start finish e.1) e))^).
  exact (@Coeq_rec_beta_cglue _ _ start finish _ node_in edge_in e.1)^.
Defined.
Definition include_local : local -> glued B c :=
  CapRestriction.CapRestriction.diagram_map body rim B c (fun _=>s) k (fun _=>idmap) (fun _ _=>1).
Local Notation read := (CapGraphEdges.CapGraphEdges.read_graph l r X D a b).
Local Notation embed := (CapGluing.CapGluing.include_cap_graph l r X D a b s).
Definition subgraph_agreement (z:graph) :
 include_local (lift_graph z) = read (embed (erase z)) :=
   ap include_local (confine z) @ ap (reg B c s) (in_body_agrees z) @
   (CapGraphEdges.CapGraphEdges.read_cap l r X D a b s (erase z))^.
Definition radial_agreement (z:graph) :
 subgraph_agreement z @ CapGraphEdges.CapGraphEdges.read_cap l r X D a b s (erase z) =
   ap include_local (confine z) @ ap (reg B c s) (in_body_agrees z) :=
 concat_pV_p _ _.
Local Notation cone := CapCellChart.CapCellChart.cone.
Local Notation natural := (CapRestriction.CapRestriction.cone_natural body rim B c
  (fun _=>s) k (fun _=>idmap) (fun _ _=>1)).
Local Notation to_big := (functor_join (fun _:Unit=>s) k).
Definition graph_image (z:graph) :
 to_big (cone body rim (lift_graph z)) = cone B c (read (embed (erase z))) :=
  (natural (lift_graph z))^ @ ap (cone B c) (subgraph_agreement z).
Definition small_radius (z:graph) : cone body rim (lift_graph z)=joinl tt :=
  ap (cone body rim) (confine z).
Definition large_radius (z:graph) : cone B c (read (embed (erase z)))=joinl s :=
  ap (cone B c) (CapGraphEdges.CapGraphEdges.read_cap l r X D a b s (erase z)).
Definition radius_image (z:graph) : graph_image z @ large_radius z = ap to_big (small_radius z).
Proof.
  pose (f:=cone B c). pose (u:=confine z).
  pose (h:=subgraph_agreement z). pose (w:=CapGraphEdges.CapGraphEdges.read_cap l r X D a b s (erase z)).
  pose (j:=in_body_agrees z). pose (n:=natural (lift_graph z)).
  change ((n^ @ ap f h) @ ap f w = ap to_big (ap (cone body rim) u)).
  refine (concat_pp_p _ _ _ @ whiskerL _ ((ap_pp f h w)^ @ ap (ap f) (radial_agreement z)) @ _).
  refine (whiskerL _ (ap_pp f (ap include_local u) (ap (reg B c s) j)) @ _).
  pose (q:=(ap_compose (reg B c s) f j)^ @ ap_const j (@joinl S (Coeq l r) s)).
  refine (whiskerL _ ((1 @@ q) @ concat_p1 _ @ (ap_compose include_local f u)^) @ _).
  refine (_ @ ap_compose (cone body rim) to_big u).
  apply moveR_Vp. 
  exact ((concat_p1 _)^ @ concat_Ap natural u).
Defined.

(** A closed face is a cone on its boundary. Its whole restriction lifts,
    including its two-dimensional attaching cell. *)
Context {A:Type}(bd:A->graph).
Local Notation disk := (Pushout (fun x:A=>x) (fun _:A=>tt)).
Definition small_disk : disk -> Join Unit Q :=
  Pushout_rec _ (fun t=>cone body rim (lift_graph (bd t))) (fun _=>joinl tt)
    (fun t=>small_radius (bd t)).
Definition large_disk : disk -> Join S (Coeq l r) :=
  Pushout_rec _ (fun t=>cone B c (read (embed (erase (bd t))))) (fun _=>joinl s)
    (fun t=>large_radius (bd t)).
Definition face_image : to_big o small_disk == large_disk.
Proof.
  snapply Pushout_ind; [exact (fun t=>graph_image (bd t))|reflexivity|].
  intro t. refine (@transport_paths_FlFr _ _ (to_big o small_disk) large_disk _ _ _ _ @ _).
  apply moveR_Vp_p_inv.
  refine (whiskerR (ap_compose small_disk to_big _ @ ap (ap to_big)
    (@Pushout_rec_beta_pglue _ _ _ (fun x:A=>x) (fun _:A=>tt) _
      (fun a=>cone body rim (lift_graph (bd a))) (fun _=>joinl tt) (fun a=>small_radius (bd a)) t)) _ @ _).
  refine (concat_p1 _ @ (radius_image (bd t))^ @ _).
  exact (whiskerL _ (@Pushout_rec_beta_pglue _ _ _ (fun x:A=>x) (fun _:A=>tt) _
    (fun a=>cone B c (read (embed (erase (bd a))))) (fun _=>joinl s) (fun a=>large_radius (bd a)) t)^).
Defined.
End Mark.
End CapLocalGraph.
