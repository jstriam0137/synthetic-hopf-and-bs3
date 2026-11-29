From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq GraphQuotient.
Require Import FlagCells SignedFlags Hemisphere EquatorPolygon.
Require CapEquator ColoredCaps CapIncidenceLabels.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapEquatorEdges.
Local Definition graph_transport {A:Type}{R S:A->A->Type}(p:R=S)
 (e:forall x y,R x y->S x y)(prop:forall x y,IsHProp (S x y)):
 equiv_path _ _ (ap (@GraphQuotient A) p) == functor_gq idmap e.
Proof.
 destruct p. intro x. refine ((functor_gq_idmap x)^ @ _).
 apply (functor2_gq idmap idmap (fun x y r=>r) e (fun _=>1)).
 intros u v s. exact (@path_ishprop _ (prop u v) _ _).
Defined.
Local Definition edge_glue {A E:Type}(l r:E->A)(d:E){x y:A}(p:l d=x)(q:r d=y):
 @gqglue A (fun a b=>{e:E & (l e=a)*(r e=b)}%type) _ _ (d;(p,q)) =
   (ap (@coeq _ _ l r) p)^ @ cglue d @ ap coeq q.
Proof. destruct p,q. exact ((concat_1p _)^ @ (concat_p1 _)^). Defined.

Section Polygon.
Context `{Univalence}{I S:Type}{L:I->Type} `{IsHSet I, IsHSet S} `{forall i, IsHSet(L i)}.
Local Notation P := (signed_axis_presentation I L).
Context (hv:IsHSet (flag_vertex P))(lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible (lab (flag_src P e)) (lab (flag_tgt P e))).
Local Notation zero := ColoredCaps.ColoredCaps.zero.
Local Notation elab := (ColoredCaps.ColoredCaps.elab P lab).
Local Notation V := (equator_nodes lab).
Local Notation E := (zero elab).
Local Notation F := (filtered_edge lab).
Local Notation l := (ColoredCaps.ColoredCaps.vl P lab).
Local Notation r := (ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation s := (filtered_source lab).
Local Notation t := (filtered_target lab).
Local Notation original := (CapEquator.CapEquator.equator_equiv hv lab edge).
Local Notation filtered := (filtered_polygon lab).
Local Definition arc (u v:V):= {e:flag_edge P & (flag_src P e=u.1)*(flag_tgt P e=v.1)}%type.
Local Definition arc_prop u v : IsHProp (arc u v).
Proof.
 apply hprop_allpath. intros [e [a b]] [d [h k]]. apply path_sigma_hprop.
 exact (CapIncidenceLabels.CapIncidenceLabels.edge_endpoints L e d (a @ h^) (b @ k^)).
Defined.
Local Definition prop_inc (x y:V):IsHProp (incidence lab x y) :=
 @istrunc_equiv_istrunc (arc x y) _ (CapEquator.CapEquator.arcs1 hv lab x y)^-1 (-1) (arc_prop x y).
Local Definition label (w:E):F := (w.1;((l w).2,(r w).2)).
Local Definition recover (w:F):E.
Proof. destruct w as [e [a b]]. exists e. unfold ColoredCaps.ColoredCaps.elab. rewrite a,b. reflexivity. Defined.
Definition edges : E<~>F.
Proof. refine (equiv_adjointify label recover _ _); intro u;apply path_sigma_hprop;reflexivity. Defined.
Local Definition at_left (d:E):l d=s (edges d) := path_sigma_hprop _ _ 1.
Local Definition at_right (d:E):r d=t (edges d) := path_sigma_hprop _ _ 1.
Definition direct := functor_coeq edges idmap at_left at_right.
Local Notation R := (CapEquator.CapEquator.R lab edge).
Local Notation K := (EquatorPolygon.filtered_relation lab).
Local Definition to_inc (x y:V) : R x y->incidence lab x y :=
  ((CapEquator.CapEquator.arcs1 hv lab x y)^-1 oE CapEquator.CapEquator.arcs2 hv lab edge x y).
Local Definition agrees_transport : original == functor_gq idmap to_inc.
Proof. unfold CapEquator.CapEquator.equator_equiv. apply graph_transport,prop_inc. Defined.
Local Definition to_filtered (x y:V):incidence lab x y -> K x y :=
 EquatorPolygon.raw_to_filtered lab x y o EquatorPolygon.raw_incidence lab x y.
Local Definition prop_filtered (x y:V): IsHProp (K x y).
Proof.
 apply hprop_allpath. intros [[e h] [a b]] [[d k] [a' b']]. apply path_sigma_hprop,path_sigma_hprop.
 exact (CapIncidenceLabels.CapIncidenceLabels.edge_endpoints L e d
   (ap pr1 (a @ a'^)) (ap pr1 (b @ b'^))).
Defined.
Local Definition sim : filtered o original == functor_gq idmap (fun x y u=>to_filtered x y (to_inc x y u)).
Proof.
 intro z. refine (ap filtered (agrees_transport z) @ _). apply functor_gq_compose.
Defined.
Definition direct_agrees : filtered o original == direct.
Proof.
 intro z. refine (sim z @ _). revert z. snapply Coeq_ind; [reflexivity|]. intro d.
 refine (@transport_paths_FlFr _ _ (functor_gq idmap (fun x y u=>to_filtered x y (to_inc x y u))) direct _ _ _ _ @ _).
 apply moveR_Vp_p_inv, equiv_p1_1q.
 pose (a:=(at_left d)^). pose (b:=(at_right d)^).
 pose (w:=((edges d;(a,b)):K (l d) (r d))).
 refine (functor_gq_beta_gqglue idmap _ (d;(1,1)) @ ap gqglue (@path_ishprop _ (prop_filtered _ _) _ w) @ _).
 refine (edge_glue s t (edges d) a b @ _).
 unfold a,b. rewrite ap_V,inv_V.
 exact (functor_coeq_beta_cglue edges idmap at_left at_right d)^.
Defined.
End Polygon.
End CapEquatorEdges.
