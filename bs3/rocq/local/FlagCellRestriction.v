From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Join.
Require Import FlagCells.
Require CapExplicitFlags CapClosedFace CapIncidenceLabels.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagCellRestriction.
Definition source := Pushout (fun x:Circle=>x) (fun _:Circle=>tt).
Definition include (P:FlagPresentation)(t:flag_triangle P):source->flag_realization P :=
  Pushout_rec _ (fun z=>pushl(FlagCells.boundary_loop P (t,z))) (fun _=>pushr t)
    (fun z=>pglue' (FlagCells.boundary_loop P) (@fst (flag_triangle P) Circle) (t,z)).
Definition by_labels {P Q:FlagPresentation}(p:P=Q)(t:flag_triangle P)(z:source):
  equiv_path _ _ (ap flag_realization p) (include P t z)=include Q (transport flag_triangle p t) z.
Proof. destruct p. reflexivity. Defined.
Section Sort.
Context {S V E:Type}(l r:E->V)(X D:S->Type)(a b:forall s,D s->V+X s)(F:S->Type)
  (u v w:forall s,F s->E+D s)
  (p:forall s f,CapGluing.CapGluing.start l (a s) (u s f)=CapGluing.CapGluing.start l (a s) (w s f))
  (q:forall s f,CapGluing.CapGluing.finish r (b s) (u s f)=CapGluing.CapGluing.start l (a s) (v s f))
  (h:forall s f,CapGluing.CapGluing.finish r (b s) (v s f)=CapGluing.CapGluing.finish r (b s) (w s f)).
Local Notation P := (CapGluing.CapGluing.total_presentation l r X D a b F u v w p q h).
Local Notation bd := (CapGluing.CapGluing.cap_boundary l r X D a b F u v w p q h).
Local Notation index := (CapExplicitFlags.CapExplicitFlags.reindex l r X D a b F u v w p q h).
Local Notation disks := (CapGluing.CapGluing.disks_and_circles F).
Local Notation graph := (CapGluing.CapGluing.include_cap_graph l r X D a b).
Local Notation target := (CapGluing.CapGluing.raw_total l r X D a b F bd).
Local Notation gleft := (fun f:{s:S & F s*Circle}%type=>graph f.1 (bd f.1 f.2)).
Local Notation gright := (functor_sigma idmap (fun s=>@fst (F s) Circle)).
Local Notation aligned := (CapGluing.CapGluing.boundary_image l r X D a b F u v w p q h).
Local Notation fstcircle := (@fst (flag_triangle P) Circle).
Context (s:S)(f:F s).
Local Notation sf := (@exist S F s f).
Local Notation face := (CapClosedFace.CapClosedFace.include_face l r X D a b F bd s f).
Definition reindexed_disk : index o include P sf == face.
Proof.
 snapply Pushout_ind.
 - intro z. exact (ap (pushl' gleft gright) (aligned s f z)).
 - reflexivity.
 - intro z. refine (@transport_paths_FlFr _ _ (index o include P sf) face _ _ _ _ @ _).
   apply moveR_Vp_p_inv.
   pose (t:=(sf,z)).
   refine (whiskerR (ap_compose (include P sf) index _ @ ap (ap index)
    (@Pushout_rec_beta_pglue _ _ _ (fun z:Circle=>z) (fun _:Circle=>tt) _
      (fun z=>pushl(FlagCells.boundary_loop P (sf,z))) (fun _=>pushr sf)
      (fun z=>pglue' (FlagCells.boundary_loop P) fstcircle (sf,z)) z)) _ @ _).
   pose (re:=@equiv_pushout_pglue _ _ _ (FlagCells.boundary_loop P) fstcircle _ _ _ gleft gright
      disks equiv_idmap equiv_idmap (fun tz=>aligned (fst tz).1 (fst tz).2 (snd tz)) (fun _=>1) t).
   refine (whiskerR re _ @ _). rewrite !concat_p1.
   refine (whiskerL _ _). exact (@Pushout_rec_beta_pglue _ _ _ (fun z:Circle=>z) (fun _:Circle=>tt) _
      (fun z=>pushl' gleft gright (graph s (bd s (f,z)))) (fun _=>pushr' gleft gright sf)
      (fun z=>pglue' gleft gright (s;(f,z))) z)^.
Defined.
End Sort.
End FlagCellRestriction.
