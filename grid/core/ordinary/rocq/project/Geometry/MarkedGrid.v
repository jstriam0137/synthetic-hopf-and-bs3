(** An ordinary univalent change of coordinates acts on the same
    ranked-cochain constructor at every height. Paths of the marked
    mesh simultaneously transport constants and coefficient maps. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.RegionCovers Geometry.GridRegions Cochains.BoxSections
  Geometry.ActiveGrid Geometry.BlockExchange Geometry.BlockBoundary.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope type_scope.
Local Open Scope path_scope.
Definition MarkedGrid := {C : Type0 & ((C -> C -> Type0) * (C -> nat)) * (C -> Type0)}.
Definition mark_grid (C : Type0) (le : C -> C -> Type0) (rank : C -> nat) (U : C -> Type0)
  : MarkedGrid := (C; ((le,rank),U)).
Definition grid_reindex `{Univalence} (D : Type0) (le : D -> D -> Type0) (rank : D -> nat)
    (V : D -> Type0) (C : Type0) (e : C <~> D) :
  mark_grid D le rank V = mark_grid C (fun p q => le (e p) (e q)) (rank o e) (V o e) :=
  equiv_induction_inv (fun C e => mark_grid D le rank V =
    mark_grid C (fun p q => le (e p) (e q)) (rank o e) (V o e)) 1 C e.
Definition marked_proper (s : MarkedGrid) (p q : s.1) :=
  fst (fst s.2) p q * (snd (fst s.2) p < snd (fst s.2) q)%nat.
Definition marked_weak (s : MarkedGrid) (p q : s.1) : marked_proper s p q -> fst (fst s.2) p q := fst.
Definition marked10 (s : MarkedGrid) (X : Type0) :=
  cochain10 (marked_proper s) (fst (fst s.2)) (marked_weak s) (snd (fst s.2)) (snd s.2) X.
Definition marked_const10 (s : MarkedGrid) {X : Type0} (x : X) : marked10 s X :=
  const10 (marked_proper s) (fst (fst s.2)) (marked_weak s) (snd (fst s.2)) (snd s.2) x.
Definition marked2 (s : MarkedGrid) (X : Type0) :=
  cochain2 (marked_proper s) (fst (fst s.2)) (marked_weak s) (snd (fst s.2)) (snd s.2) X.
Definition swap_axis_grid d `{Univalence} :
  mark_grid (grid_cell 16) (@face 16) (cell_dim 16) (region_member (active_target_region d)) =
  mark_grid (grid_cell 16) (@face 16) (cell_dim 16) (region_member (active_left_unit_region d)).
Proof.
  refine (grid_reindex _ (@face 16) (cell_dim 16) (region_member (active_target_region d))
    _ (block_exchange_equiv 8) @ _).
  apply (path_sigma' _ 1). apply path_prod; [apply path_prod|].
  - apply path_forall. intro p. apply path_forall. intro q.
    apply path_universe_uncurried. apply equiv_iff_hprop.
    + intro f. pose proof (block_exchange_face 8 _ _ f) as back.
      change (face (block_exchange 8 (block_exchange 8 p)) (block_exchange 8 (block_exchange 8 q))) in back.
      rewrite (block_exchange_twice 8 p), (block_exchange_twice 8 q) in back. exact back.
    + exact (block_exchange_face 8 p q).
  - apply path_forall. exact (block_exchange_rank 8).
  - apply path_forall. intro p. exact (path_universe_uncurried (actual_axis_membership d p)^-1).
Defined.
Definition marked_action (F : MarkedGrid -> Type) {s t} (p : s = t) := equiv_path _ _ (ap F p).
Definition marked_natural (F G : MarkedGrid -> Type) (f : forall s, F s -> G s) {s t} (p : s = t)
  (x : F s) : marked_action G p (f s x) = f t (marked_action F p x).
Proof. destruct p; reflexivity. Defined.
Definition marked_element (F : MarkedGrid -> Type) (x : forall s, F s)
  {s t} (p : s = t) : marked_action F p (x s) = x t.
Proof. destruct p; reflexivity. Defined.
Definition swap_axis_cochains10 `{Univalence} d X := marked_action (fun s => marked10 s X) (swap_axis_grid d).
Definition swap_axis_constant10 `{Univalence} d (X : Type0) (x : X) :
  swap_axis_cochains10 d X (marked_const10 _ x) = marked_const10 _ x :=
  marked_element (fun s => marked10 s X) (fun s => marked_const10 s x) (swap_axis_grid d).
