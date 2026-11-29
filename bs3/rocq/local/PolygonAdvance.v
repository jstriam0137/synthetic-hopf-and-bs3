From HoTT Require Import Basics Types HSet Truncations Colimits.Coeq.
Require Import PolygonSemicircles.
Local Open Scope path_scope.

(** These forms of the Coq-HoTT coequalizer functor laws retain their
    point computation. It is needed when counting crossings in a walk. *)
Local Definition graph_compose {B A f g B' A' f' g' B'' A'' f'' g''}
    (h:B->B') (k:A->A') (p:k o f == f' o h) (q:k o g == g' o h)
    (h':B'->B'') (k':A'->A'') (p':k' o f' == f'' o h') (q':k' o g' == g'' o h') :
  functor_coeq (h' o h) (k' o k) (fun b=>ap k' (p b) @ p' (h b)) (fun b=>ap k' (q b) @ q' (h b)) ==
    functor_coeq h' k' p' q' o functor_coeq h k p q.
Proof.
  refine (Coeq_ind _ (fun a=>1) _); cbn; intro b. transport_paths FlFr.
  apply equiv_p1_1q; symmetry. rewrite ap_compose.
  rewrite !functor_coeq_beta_cglue, !ap_pp, functor_coeq_beta_cglue.
  rewrite <- !ap_compose. cbn. rewrite !ap_V, ap_pp, inv_pp, <- ap_compose, !concat_p_pp.
  reflexivity.
Defined.
Local Definition graph_relabel {B A f g B' A' f' g'} `{IsHSet A'}
    (h:B->B') (k:A->A') (p:k o f == f' o h) (q:k o g == g' o h)
    (h':B->B') (k':A->A') (p':k' o f == f' o h') (q':k' o g == g' o h')
    (r:h==h') (s:k==k') : functor_coeq h k p q == functor_coeq h' k' p' q'.
Proof.
  refine (Coeq_ind _ (fun a=>ap coeq (s a)) _); cbn; intro b.
  transport_paths FlFr. rewrite !functor_coeq_beta_cglue.
  Open Scope long_path_scope.
  rewrite 2 ap_V, !concat_p_pp. apply moveL_pV.
  rewrite <- (ap_pp (@coeq _ _ f' g') (s (f b)) (p' b)).
  rewrite (path_ishprop (s (f b) @ p' b) (p b @ ap f' (r b))), ap_pp.
  rewrite !concat_pp_p. apply whiskerL.
  rewrite <- (ap_pp (@coeq _ _ f' g') (s (g b)) (q' b)).
  rewrite (path_ishprop (s (g b) @ q' b) (q b @ ap g' (r b))), ap_pp.
  rewrite concat_V_pp, <- 2 ap_compose. exact (concat_Ap (@cglue _ _ f' g') (r b))^.
  Close Scope long_path_scope.
Defined.
Section Advance.
Context {X:Type} `{IsHSet X} (next:X->X).
Local Notation G := (Coeq idmap next).
Fixpoint iterate (n:nat) (x:X) : X := match n with O=>x | S m=>iterate m (next x) end.
Fixpoint commute (n:nat) (x:X) : iterate n (next x) = next (iterate n x) :=
  match n with O=>1 | S m=>commute m (next x) end.
Fixpoint vertex_path (n:nat) (x:X) :
  polygon_advance next n (coeq x) = coeq (iterate n x) :> G :=
  match n with O=>1 | S m=>vertex_path m (next x) end.
Local Definition on_graph (h:X->X) (c:h o next == next o h) : G->G :=
  functor_coeq h h (fun _=>1) c.
Local Definition step : polygon_step next == on_graph next (fun _=>1).
Proof.
  simple refine (Coeq_ind _ (fun _=>1) _). intro x.
  rewrite (transport_paths_FlFr (f:=polygon_step next) (g:=on_graph next (fun _=>1)) (cglue x)).
  rewrite concat_p1. apply moveR_Vp. rewrite concat_p1.
  unfold polygon_step, on_graph.
  rewrite (Coeq_rec_beta_cglue (f:=idmap) (g:=next) G (fun z=>coeq (next z)) (fun z=>cglue (next z)) x),
    (functor_coeq_beta_cglue (f:=idmap) (g:=next) (f':=idmap) (g':=next) next next (fun _=>1) (fun _=>1) x).
  rewrite concat_1p, concat_p1. reflexivity.
Defined.
Local Definition graph_iteration (n:nat) := on_graph (iterate n) (commute n).
Local Definition chain (n:nat) : on_graph (iterate n o next) (commute (S n)) ==
  graph_iteration n o on_graph next (fun _=>1).
Proof.
  pose (cat := graph_compose (f:=idmap) (g:=next) (f':=idmap) (g':=next)
    (f'':=idmap) (g'':=next) next next (fun _=>1) (fun _=>1)
    (iterate n) (iterate n) (fun _=>1) (commute n)).
  intro z. refine (_ @ cat z).
  exact (graph_relabel _ _ _ _ _ _ _ _ (fun _=>1) (fun _=>1) z).

Defined.
Definition realized_iteration (n:nat) :
  {k:polygon_advance next n == graph_iteration n & forall x,k (coeq x)=vertex_path n x}.
Proof.
  induction n as [|n h].
  - exists (fun z=>(functor_coeq_idmap z)^). reflexivity.
  - exists (fun z=> h.1 (polygon_step next z) @ ap (graph_iteration n) (step z) @ (chain n z)^).
    intro x. rewrite (h.2 (next x)).
    assert (s:step (coeq x)=1) by reflexivity.
    assert (c:chain n (coeq x)=1) by reflexivity.
    rewrite s,c. exact (concat_p1 (vertex_path n (next x) @ 1) @ concat_p1 (vertex_path n (next x))).
Defined.
Definition realized_relabel (n:nat) (h:X->X) (c:h o next == next o h) (p:iterate n == h) :
  {k:polygon_advance next n == on_graph h c &
    forall x,k (coeq x)=vertex_path n x @ ap coeq (p x)}.
Proof.
  pose (rel := graph_relabel (f:=idmap) (g:=next) (f':=idmap) (g':=next)
    (iterate n) (iterate n) (fun _=>1) (commute n) h h (fun _=>1) c p p).

  exists (fun z=>(realized_iteration n).1 z @ rel z). intro x.
  exact (ap (fun t=>t @ ap coeq (p x)) ((realized_iteration n).2 x)).
Defined.
End Advance.
