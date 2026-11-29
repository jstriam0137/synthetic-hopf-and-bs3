From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require CapGluing CapCellChart CapLocalGraph FlagMarkedBoundary.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CapClosedFace.
Section Cone.
Context {S V E:Type}(l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s)
  (F:S->Type)(bd:forall s,F s*Circle->CapGluing.CapGluing.unsorted_cap l r X D a b s)(s:S)(f:F s).
Local Notation graph := (CapGluing.CapGluing.unsorted_cap l r X D a b s).
Local Notation join_graph := (CapCellChart.CapCellChart.collapsed_graph l r X D a b).
Local Notation read := (CapGluing.CapGluing.include_cap_graph l r X D a b s).
Local Notation move := (CapCellChart.CapCellChart.collapse_cap l r X D a b s).
Local Notation unit_map := (fun _:Circle=>tt).
Local Notation disk := (Pushout (fun x:Circle=>x) unit_map).
Local Notation total := (CapGluing.CapGluing.raw_total l r X D a b F bd).
Local Notation chart := (CapCellChart.CapCellChart.attach_chart l r X D a b F bd).
Definition cone_read (curve:Circle->graph) : disk->Join S (Coeq l r) :=
  Pushout_rec _ (fun z=>join_graph (read (curve z))) (fun _=>joinl s) (fun z=>move (curve z)).
Definition include_face : disk->total :=
  Pushout_rec _ (fun z=>pushl (read (bd s (f,z)))) (fun _=>pushr (s;f)) (fun z=>pglue (s;(f,z))).
Definition restriction : chart o include_face == cone_read (fun z=>bd s (f,z)).
Proof.
  snapply Pushout_ind; [reflexivity|reflexivity|]. intro z.
  refine (@transport_paths_FlFr _ _ (chart o include_face) (cone_read _) _ _ _ _ @ _).
  apply moveR_Vp_p_inv,equiv_p1_1q.
  refine (ap_compose include_face chart _ @ ap (ap chart)
    (@Pushout_rec_beta_pglue _ _ _ (fun x:Circle=>x) unit_map _
      (fun u=>pushl (read (bd s (f,u)))) (fun _=>pushr (s;f)) (fun u=>pglue (s;(f,u))) z) @ _).
  refine (CapCellChart.CapCellChart.face_glue l r X D a b F bd s f z @ _).
  exact (@Pushout_rec_beta_pglue _ _ _ (fun x:Circle=>x) unit_map _
    (fun u=>join_graph (read (bd s (f,u)) )) (fun _=>joinl s) (fun u=>move (bd s (f,u))) z)^.
Defined.
Context {Q:Type}(k:Q->Coeq l r).
Local Notation marked := (CapLocalGraph.CapLocalGraph.graph l r X D a b s Q k).
Local Notation erase := (CapLocalGraph.CapLocalGraph.erase l r X D a b s Q k).
Definition small_face (curve:Circle->marked) := CapLocalGraph.CapLocalGraph.small_disk l r X D a b s Q k curve.
Definition face_agrees `{Funext} (curve:Circle->marked)(agreement:forall z,erase (curve z)=bd s (f,z)) v :
 functor_join (fun _:Unit=>s) k (small_face curve v) = chart (include_face v) :=
   CapLocalGraph.CapLocalGraph.face_image l r X D a b s Q k curve v @
   ap (fun g=>cone_read g v) (path_forall _ _ agreement) @ (restriction v)^.
End Cone.
End CapClosedFace.
