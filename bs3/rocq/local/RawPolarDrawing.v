From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Pushout Coeq.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require CapCellChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module RawPolarDrawing.
Local Notation create:=CapCellChart.CapCellChart.attach_chart.
Local Notation graph:=CapCellChart.CapCellChart.collapsed_graph.
Local Notation spoke:=CapCellChart.CapCellChart.collapse_cap.
Local Notation cap_graph:=CapGluing.CapGluing.unsorted_cap.
Local Notation whole_graph:=CapGluing.CapGluing.unsorted.
Local Notation inject:=CapGluing.CapGluing.include_cap_graph.
Section Cap.
Context {S V E Y:Type}(l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s)
 (F:S->Type)(boundary:forall s,F s*Circle->cap_graph l r X D a b s).
Let left (z:{s:S & F s*Circle}%type):=inject l r X D a b z.1 (boundary z.1 z.2).
Let right:=functor_sigma idmap (fun s=>@fst (F s) Circle).
Context (post:Join S (Coeq l r)->Y)(f:whole_graph l r X D a b->Y)
 (center:S->Y)(radius:forall s z,f(inject l r X D a b s z)=center s).
Definition drawing:=@Pushout_rec _ _ _ left right Y f (fun z=>center z.1)
   (fun z=>radius z.1 (boundary z.1 z.2)).
Let chart:=post o create l r X D a b F boundary.
Context (g:f==post o graph l r X D a b)(h:forall s,center s=post(joinl s))
 (agrees:forall s z,radius s z @ h s
      =g(inject l r X D a b s z) @ ap post (spoke l r X D a b s z)).
Definition compare:drawing==chart.
Proof.
 snapply Pushout_ind; [exact g | exact (fun t=>h t.1) |].
 intros [s [t z]]. refine (@transport_paths_FlFr _ _ drawing chart _ _ _ _ @ _).
 apply moveR_Vp_p_inv.
 refine (whiskerR (@Pushout_rec_beta_pglue _ _ _ left right Y f (fun i=>center i.1)
    (fun i=>radius i.1 (boundary i.1 i.2)) (s;(t,z))) _ @ agrees s (boundary s (t,z)) @ _).
 apply whiskerL.
 refine (ap (ap post) (CapCellChart.CapCellChart.face_glue l r X D a b F boundary s t z)^ @ _).
 exact (ap_compose (create l r X D a b F boundary) post (pglue' left right (s;(t,z))))^.
Defined.
Definition on_graph (v:whole_graph l r X D a b):compare (pushl v)=g v:=1.
End Cap.
End RawPolarDrawing.
