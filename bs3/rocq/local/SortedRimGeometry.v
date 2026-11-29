From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq Pushout.
Require CapCellChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedRimGeometry.
Module G:=CapGluing.CapGluing.
Module R:=CapGraphEdges.CapGraphEdges.
Section Rim.
Context {V E X D Y:Type}(l r:E->V)(a b:D->V+X).
Local Notation left:=(G.start l a).
Local Notation right:=(G.finish r b).
Local Notation vertex:=(fun v:V=>@coeq _ _ left right (inl v)).
Local Notation edge:=(fun e:E=>@cglue _ _ left right (inl e)).
Local Notation embed:=(G.embed_equator l r a b).
Context (h:G.union_graph l r a b->Y)(f:Coeq l r->Y)
 (node:forall v,h(vertex v)=f(coeq v))
 (dart:forall e,ap h (edge e) @ node(r e)=node(l e) @ ap f (cglue e)).
Definition follows:h o embed==f.
Proof.
 snapply Coeq_ind;[exact node|]. intro e.
 refine (@transport_paths_FlFr _ _ (h o embed) f _ _ _ _ @ _).
 apply moveR_Vp_p_inv.
 exact (whiskerR (ap_compose embed h _ @ ap (ap h)
   (@Coeq_rec_beta_cglue _ _ l r _ vertex edge e)) _ @ dart e).
Defined.
End Rim.
Section Sorting.
Context {S V E:Type}(l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s).
Local Notation body:=(G.Fcap l r X D a b).
Local Notation inclusion:=(G.cap_equator l r X D a b).
Local Notation incl:=(G.include_cap_graph l r X D a b).
Local Notation part s := (G.embed_equator l r (a s) (b s)).
Local Notation big_a:=(G.global_a X D a).
Local Notation big_b:=(G.global_b X D b).
Definition rim:=G.embed_equator l r big_a big_b.
Local Notation chart:=(R.read_graph l r X D a b).
Local Notation filtered s := (G.filter_graph l r (a s) (b s)).
Definition outside:chart o rim==G.equator body inclusion.
Proof.
 refine (follows l r big_a big_b chart (G.equator body inclusion) (fun _=>1) _).
 intro e. apply equiv_p1_1q.
 exact (@Coeq_rec_beta_cglue _ _ _ _ _ (R.read_vertex l r X D a b) (R.read_edge l r X D a b) (inl e)).
Defined.
Definition inside (s:S):filtered s o part s==inclusion s.
Proof.
 refine (follows l r (a s) (b s) (filtered s) (inclusion s) (fun _=>1) _).
 intro e. apply equiv_p1_1q.
 exact (@Coeq_rec_beta_cglue _ _ _ _ _ (G.vertex_in l r (a s) (b s)) (G.edge_in l r (a s) (b s)) (inl e)).
Defined.
Definition included (s:S):incl s o part s==rim.
Proof.
 refine (follows l r (a s) (b s) (incl s) rim (fun _=>1) _).
 intro e. apply equiv_p1_1q.
 refine (G.boundary_edge l r X D a b s (inl e) @ _).
 exact (@Coeq_rec_beta_cglue _ _ l r _
   (fun v=>@coeq _ _ (G.start l big_a) (G.finish r big_b) (inl v))
   (fun t=>@cglue _ _ (G.start l big_a) (G.finish r big_b) (inl t)) e)^.
Defined.
Context (one:IsTrunc 1 (G.glued body inclusion)).
Local Existing Instance one.
Definition seam (s:S)(q:Coeq l r):
 (ap chart (included s q)^ @ R.read_cap l r X D a b s (part s q)) @
    ap (G.region body inclusion s) (inside s q) =
 outside q @ G.from_region body inclusion s q.
Proof.
 revert q. snapply Coeq_ind_hprop;[exact _|].
 intro v. cbn [follows inside outside included ap inverse]. apply concat_p1.
Defined.
End Sorting.
End SortedRimGeometry.
