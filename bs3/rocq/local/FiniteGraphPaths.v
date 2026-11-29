From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle Finite.Fin Finite.Finite.
Require Import FlagCells.
Require DecidableBouquet.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FiniteGraphPaths.
Section Choice.
Context {V:Type} `{Finite V}.
Definition choose_points (P:V->Type) (h:forall v,merely (P v)) : merely (forall v,P v).
Proof.
  pose proof (merely_equiv_fin V) as e. strip_truncations.
  pose (Q:=P o e^-1).
  pose (k:=fun x=>h (e^-1 x) : merely (Q x)).
  refine (Trunc_functor (X:=forall x:Fin (fcard V),Q x) (-1) (fun m v=>eissect e v # m (e v)) _).
  clearbody k Q. clear P h e. generalize dependent (fcard V). intros n Q k.
  induction n as [|n ih].
  - exact (tr (Empty_ind Q)).
  - specialize (ih (Q o inl) (k o inl)). pose proof (k (inr tt)) as last.
    strip_truncations. exact (tr (sum_ind Q ih (Unit_ind last))).
Defined.
End Choice.
Section Graph.
Context `{Univalence} {E:Set} `{DecidablePaths E} {V:Type} (l r:E->V).
Local Notation G := (Coeq l r).
Local Notation B := (DecidableBouquet.DecidableBouquet.bouquet E).
Local Notation origin := (DecidableBouquet.DecidableBouquet.origin E).
Local Notation turn := (DecidableBouquet.DecidableBouquet.turn_path E).
Section Tree.
Context (s:V)(reach:forall x:V,@coeq _ _ l r s=coeq x).
Local Definition out : G->B := Coeq_rec B (const origin) turn.
Local Definition back : B->G :=
  @Coeq_rec _ _ (@const E Unit tt) (@const E Unit tt) G (const (coeq s))
   (fun u=>reach (l u) @ cglue u @ (reach (r u))^).
Local Definition section_path : back o out == idmap.
Proof.
  snapply Coeq_ind. 1:exact reach.
  intro t. refine (@transport_paths_FlFr _ _ (back o out) idmap _ _ _ _ @ _).
  apply moveR_Vp_p_inv. rewrite (ap_idmap (cglue t)), (ap_compose out back).
  refine (whiskerR (ap (ap back) (@Coeq_rec_beta_cglue _ _ l r B (const origin) turn t)) _ @ _).
  refine (whiskerR (@Coeq_rec_beta_cglue _ _ (@const E Unit tt) (@const E Unit tt) G (const (coeq s))
     (fun u=>reach (l u) @ cglue u @ (reach (r u))^) t) _ @ _).
  apply concat_pV_p.
Defined.
Definition rooted_graph : IsTrunc 1 G :=
  DecidableBouquet.DecidableBouquet.retract_groupoid out back section_path
   (DecidableBouquet.DecidableBouquet.groupoid E).
End Tree.
Definition connected_graph (fin:Finite V) (reach:forall x y:V,merely (@coeq _ _ l r x=coeq y)):
 IsTrunc 1 G.
Proof.
  apply istrunc_S. intros x y. revert x. snapply Coeq_ind_hprop. 1:exact _.
  intro v. pose proof (@choose_points V fin _ (reach v)) as k. strip_truncations.
  exact (@istrunc_paths _ 0 (rooted_graph v k) _ _).
Defined.
End Graph.
Section Flags.
Context `{Univalence} (P:FlagPresentation).
Definition graph_component : flag_realization P->Tr 0 (FlagCells.flag_graph P).
Proof.
  snapply Pushout_rec.
  - exact tr.
  - intro t. exact (tr (FlagCells.boundary_loop P (t,base))).
  - intros [t z]. pose proof (@merely_path_is0connected _ Circle _ z base) as q.
    strip_truncations. exact (ap (fun u=>tr (FlagCells.boundary_loop P (t,u))) q).
Defined.
Definition vertex_paths (c:IsConnected (Tr 0) (flag_realization P)) (v w:flag_vertex P) :
 merely (@coeq _ _ (flag_src P) (flag_tgt P) v = coeq w).
Proof.
  pose proof (@merely_path_is0connected _ _ c (@pushl _ _ _ (FlagCells.boundary_loop P) (@fst (flag_triangle P) Circle) (coeq v)) (pushl (coeq w))) as q.
  strip_truncations. exact ((@equiv_path_Tr H (-1) _ _ _)^-1 (ap graph_component q)).
Defined.
End Flags.
End FiniteGraphPaths.
