From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq GraphQuotient.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags Hemisphere EquatorPolygon.
Require CapSectorCode CapEquatorBeta AngularCodeAnchor.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CapSectorAnchor.
Local Notation ray := IncidenceFans.IncidenceFans.ray.
Local Definition transport_at {A:Type}{R S:A->A->Type}(p:R=S)
 (e:forall x y,R x y->S x y)(prop:forall x y,IsHProp(S x y))(x:A):
 CapEquatorEdges.CapEquatorEdges.graph_transport p e prop (gq x) =
 CapEquatorBeta.CapEquatorBeta.graph_path_at_vertex p x.
Proof. destruct p. reflexivity. Defined.
Local Definition move_back {A B:Type}(f:A<~>B){x y:A}(p:x=y):
 ap f^-1 (ap f p)^ @ eissect f x = eissect f y @ p^.
Proof. destruct p. exact (concat_1p _ @ (concat_p1 _)^). Defined.
Section Cap.
Context `{Univalence}{I S:Type}{L:I->Type} `{IsHSet I, IsHSet S} `{forall i,IsHSet(L i)}.
Local Notation P := (signed_axis_presentation I L).
Context (hv:IsHSet(flag_vertex P))(lab:flag_vertex P->cap_label S)
  (edge:forall e,compatible(lab(flag_src P e))(lab(flag_tgt P e))).
Local Notation vl := (ColoredCaps.ColoredCaps.vl P lab).
Local Notation vr := (ColoredCaps.ColoredCaps.vr P lab edge).
Local Notation fs := (filtered_source lab).
Local Notation ft := (filtered_target lab).
Local Notation raw := (CapEquator.CapEquator.equator_equiv hv lab edge).
Local Notation flt := (filtered_polygon lab).
Local Notation beta := (CapEquatorBeta.CapEquatorBeta.equator_graph_vertex hv lab edge).
Local Notation direct := (CapEquatorEdges.CapEquatorEdges.direct_agrees hv lab edge).
Local Definition direct_at (w:equator_nodes lab): direct (coeq w) = ap flt (beta w).
Proof.
 unfold CapEquatorEdges.CapEquatorEdges.direct_agrees, CapEquatorEdges.CapEquatorEdges.sim.
 refine (concat_p1 _ @ concat_p1 _ @ _).
 lazymatch goal with |- ap ?f ?a = ap ?f ?b =>
  let cmp:=constr:(ltac:(apply transport_at):a=b) in exact (ap (fun u=>ap f u) cmp) end.
Defined.
Context {N D Tags:Type}(l r:D->N)(e:D<~>filtered_edge lab)(v:N<~>equator_nodes lab)
  (p:forall z,v(l z)=fs(e z))(q:forall z,v(r z)=ft(e z)).
Local Notation poly := (functor_coeq e v p q).
Context (read:equator_graph lab->Join Bool Tags).
Local Notation code := SharedAngularCode.SharedAngularCode.code.
Context (c:code l r (read o flt^-1 o poly)).
Local Notation mid := (CapSectorCode.CapSectorCode.middle lab l r e v p q read c).
Local Notation labels := (CapSectorCode.CapSectorCode.labels hv lab edge l r e v p q read c).
Definition computes (z:N):
 (labels(v z)).2 @ ap ray (ap (fun a=>(c a).1) (eissect v z)) =
 ap read (beta (v z)) @ (c z).2.
Proof.
 pose (k:=CapSectorCode.CapSectorCode.close hv lab edge read (coeq(v z))).
 change ((k^ @ (mid (v z)).2) @ ap ray (ap (fun a=>(c a).1) (eissect v z))
  = ap read (beta (v z)) @ (c z).2).
 refine (concat_pp_p _ _ _ @ whiskerL k^ _ @ _).
 - exact (AngularCodeAnchor.AngularCodeAnchor.computes _ _ _ _ e v p q _ _ (fun _=>1) c z @ concat_1p _).
 - refine (whiskerR _ ((c z).2)).
   unfold k,CapSectorCode.CapSectorCode.close.
   rewrite direct_at.
   rewrite (move_back flt (beta (v z))). change ((ap read (1 @ (beta (v z))^))^=ap read (beta (v z))).
   rewrite concat_1p,ap_V. apply inv_V.
Defined.
End Cap.
End CapSectorAnchor.
