From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells SignedFlags.
Require ThreeRayFlagMap SpokeEdgeReduction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ThreeRayRim.
Import ThreeRaySegments.ThreeRaySegments.
Local Notation near := SpokeEdgeReduction.SpokeEdgeReduction.adjacent.
Local Notation line := SpokeEdgeReduction.SpokeEdgeReduction.arc.
Local Notation see := IncidenceFans.IncidenceFans.ray.
Section Equator.
Context {A D V:Type} `{IsHSet A,IsHSet D}(s:V->A+D).
Definition label (x:Bool+V):labels Bool A D := functor_sum idmap s x.
Definition embedded (u:A+D):Join A D:=match u with inl a=>joinl a | inr d=>joinr d end.
Definition side (v:V):Join A D:=embedded(s v).
Definition inner (u:A+D):@ray Bool A D (inr u)=joinr(embedded u).
Proof. destruct u;reflexivity. Defined.
Definition include:Join Bool V->space Bool A D:=functor_join idmap side.
Definition node (x:Bool+V):ray(label x)=include(see x).
Proof. destruct x as [b|v];[reflexivity|exact (inner(s v))]. Defined.
Local Definition out_edge (b:Bool)(u:A+D)(e:adjacent (inl b)(inr u)): segment _ _ e @ inner u=jglue b (embedded u).
Proof. destruct u;apply concat_p1. Defined.
Local Definition in_edge (u:A+D)(b:Bool)(e:adjacent (inr u)(inl b)):segment _ _ e @ 1=inner u @ (jglue b (embedded u))^.
Proof. destruct u;exact (concat_p1 _ @ (concat_1p _)^). Defined.
Local Definition constant (z:labels Bool A D)(e:adjacent z z):segment z z e=1.
Proof. destruct z as [n|[a|d]];assert (w:e=1) by apply path_ishprop;destruct w^;reflexivity. Defined.
Definition edges (x y:Bool+V)(c:near x y)(e:adjacent (label x) (label y)):
 segment _ _ e @ node y = node x @ ap include (line x y c).
Proof.
 destruct x as [n|u],y as [m|v].
 - destruct c. assert (p:e=1) by apply path_ishprop. destruct p^. reflexivity.
 - change (segment (inl n) (inr (s v)) e @ node (inr v)=1 @ ap include (jglue n v)).
   refine (_ @ (concat_1p _)^). refine (_ @ (functor_join_beta_jglue idmap side n v)^).
   apply out_edge.
 - change (segment (inr (s u)) (inl m) e @ 1=node (inr u) @ ap include (jglue m u)^).
   refine (in_edge (s u) m e @ whiskerL _ _). exact (ap inverse (functor_join_beta_jglue idmap side m u)^ @ (ap_V include (jglue m u))^).
 - destruct c. rewrite constant. exact (concat_1p _ @ (concat_p1 _)^).
Defined.
End Equator.

Section Restrict.
Context {I:Type}(L:I->Type){F Z Y:Type}(l r:Z->F)
 (v:F->flag_vertex(signed_axis_presentation I L))(e:Z->flag_edge(signed_axis_presentation I L)).
Local Notation P := (signed_axis_presentation I L).
Context (left:forall i,v(l i)=flag_src P(e i))(right:forall i,v(r i)=flag_tgt P(e i)).
Definition rim_graph : Coeq l r->FlagCells.flag_graph P :=
 functor_coeq e v left right.
Definition rim := (@pushl _ _ _ (FlagCells.boundary_loop P) (@fst (flag_triangle P) Circle.Circle)) o rim_graph.
Context (chart:flag_realization P->Y)(g:Coeq l r->Y)
 (vertex:forall x,chart(rim (coeq x))=g(coeq x)).
Definition compare (dart:forall i,ap (chart o rim) (cglue i) @ vertex(r i)
 =vertex(l i) @ ap g (cglue i)):chart o rim==g.
Proof. snapply Coeq_ind;[exact vertex|]. intro i. refine (@transport_paths_FlFr _ _ (chart o rim) g _ _ _ _ @ _).
 apply moveR_Vp_p_inv. exact (dart i). Defined.
End Restrict.
End ThreeRayRim.
