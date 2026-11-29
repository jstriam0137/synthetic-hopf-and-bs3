From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells Hemisphere VertexLinks OrbitDimension MarkedDimension.
Require ColoredCaps.
Local Open Scope path_scope.
Module FiniteVertexLinks.
Module K:=VertexLinks.VertexLinks.
Module C:=ColoredCaps.ColoredCaps.

(** Vertices of the link of a marked point are oriented incident edges. An
    edge of a link consists of an original edge and an admissible marked
    vertex. Thus finiteness of the total edge set suffices even when
    the parameter space has isotropy. *)
Section Marked.
Context `{Univalence} {B:Type}(P:B->FlagPresentation)
 (simple:forall t,K.simple (P t))
 (ev:forall t,Finite (flag_vertex (P t))) (bool_finite:Finite Bool)
 (edge_orbits:Finite {t:B & flag_edge (P t)})
 (label:forall t,flag_vertex (P t)->flag_vertex (P t)->cap_label Bool)
 (code:forall t v,K.coding (P t) v (label t v))
 (ok:forall t v,K.edge_fit (P t) (label t v)).
Local Existing Instance ev.
Local Existing Instance bool_finite.
Local Existing Instance edge_orbits.
Local Definition total_nodes (t:B):{v:flag_vertex (P t) & C.zero (label t v)}
 <~> (flag_edge (P t)*Bool)%type.
Proof.
 refine ((equiv_fibration_replacement (K.ends (P t)))^-1 oE _).
 snapply equiv_adjointify.
 - intros [v [w z]]. exact ((v,w);fst (snd (code t v) w) z).
 - intros [[v w] z]. exact (v;(w;snd (snd (code t v) w) z)).
 - intros [[v w] z]. exact (ap (fun k:hfiber (K.ends (P t)) (v,w)=>((v,w);k):sig (hfiber (K.ends (P t)))) (@path_ishprop _ (simple t v w) _ _)).
 - intros [v [w z]]. apply (ap (fun a=> (v;a))),path_sigma_hprop;reflexivity.
Defined.
Local Definition marked:={t:B & flag_vertex (P t)}.
Local Definition nodes (m:marked):=C.zero (label m.1 m.2).
Local Definition arcs (m:marked):=C.zero (C.elab (P m.1) (label m.1 m.2)).
Local Definition nodes_finite:Finite (sig nodes).
Proof.
 assert (fin:Finite ({t:B & flag_edge (P t)}*Bool)) by exact (@finite_prod _ _ edge_orbits bool_finite).
 refine (finite_equiv' _ (equiv_sigma_assoc (fun t=>flag_vertex (P t)) nodes oE _) fin).
 refine (equiv_functor_sigma_id (fun t=>(total_nodes t)^-1) oE _).
 snapply equiv_adjointify.
 - intros [[t e] b]. exact (t;(e,b)).
 - intros [t [e b]]. exact ((t;e),b).
 - intros [t [e b]]. reflexivity.
 - intros [[t e] b]. reflexivity.
Defined.
Local Definition arcs_finite:Finite (sig arcs).
Proof.
 pose (V:=fun (d:{t:B & flag_edge (P t)}) => {v:flag_vertex (P d.1) & C.elab (P d.1) (label d.1 v) d.2 = inr tt}).
 assert (fin:Finite (sig V)).
 { apply (@finite_sigma _ V edge_orbits). intro d. unfold V. apply finite_sigma;exact _. }
 refine (finite_equiv' _ _ fin). snapply equiv_adjointify.
 - intros [[t e] [v p]]. exact ((t;v);(e;p)).
 - intros [[t v] [e p]]. exact ((t;e);(v;p)).
 - intros [[t v] [e p]]. reflexivity.
 - intros [[t e] [v p]]. reflexivity.
Defined.
Local Definition left (m:marked):arcs m->nodes m:=C.vl (P m.1) (label m.1 m.2).
Local Definition right (m:marked):arcs m->nodes m:=C.vr (P m.1) (label m.1 m.2) (ok m.1 m.2).
Definition link_dimension:dimension_at_most 1 {m:marked & C.equator (P m.1) (label m.1 m.2) (ok m.1 m.2)}.
Proof.
 intros A c. pose (Q:=fun m:marked=>fun z:Coeq (left m) (right m)=>A (m;z)).
 pose (V:=fun u:sig nodes=>Q u.1 (coeq u.2)).
 pose proof (@center _ (@finite_sections_connected _ _ nodes_finite (-1) V
   (fun u=>@isconnected_pred _ _ (c _)))) as k. strip_truncations.
 pose (E:=fun u:sig arcs => transport (Q u.1) (cglue u.2) (k (u.1;left u.1 u.2))= k (u.1;right u.1 u.2)).
 pose proof (@center _ (@finite_sections_connected _ _ arcs_finite (-1) E
   (fun u=>@isconnected_paths _ (-1) _ (c _) _ _))) as g. strip_truncations.
 apply tr. intros [m z]. exact (Coeq_ind (Q m) (fun n=>k (m;n)) (fun e=>g (m;e)) z).
Defined.
End Marked.
End FiniteVertexLinks.
