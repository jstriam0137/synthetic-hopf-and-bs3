(** Change only the source grid of a collage, retaining the target and
    the assignment of each source cell to its actual principal target box. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Carriers.OctonionCarrierCore Cochains.SectionRestriction Cochains.RegionCovers
  Cochains.BoxSections Geometry.GridRegions Geometry.ActiveGrid Geometry.BlockExchange Geometry.BlockBoundary
  Geometry.MarkedGrid Carriers.CollageBase Carriers.PrincipalGrid Carriers.UnitWallCarrier.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Definition CarrierMarkedGrid {D : Type0} (le : D -> D -> Type0) :=
  {s : MarkedGrid & s.1 -> DecidableRegion le}.
Definition carrier_mark {D : Type0} {tl : D -> D -> Type0} (C : Type0)
  (le : C -> C -> Type0) (rank : C -> nat) (U : C -> Type0) (box : C -> DecidableRegion tl) :
  CarrierMarkedGrid tl := (mark_grid C le rank U;box).
Definition carrier_mark_reindex `{Univalence} {D : Type0} {tl : D -> D -> Type0}
  (A : Type0) (le : A -> A -> Type0) (rank : A -> nat) (U : A -> Type0)
  (box : A -> DecidableRegion tl) (C : Type0) (e : C <~> A) :
  carrier_mark A le rank U box =
  carrier_mark C (fun p q => le (e p) (e q)) (rank o e) (U o e) (box o e) :=
  equiv_induction_inv (fun C e => carrier_mark A le rank U box =
    carrier_mark C (fun p q => le (e p) (e q)) (rank o e) (U o e) (box o e)) 1 C e.
Definition principal_axis_mark `{Funext} d side :=
  carrier_mark (grid_cell 16) (@face 16) (cell_dim 16) (region_member (unit_axis_regions d side))
    (fun p => principal_grid_region 16 (select_axis side p)).
Definition change_carrier_mark {C D : Type0} {tl : D -> D -> Type0}
  (K : C -> DecidableRegion tl) {l l' : C -> C -> Type0}
  {r r' : C -> nat} {u u' : C -> Type0} (hl : l = l') (hr : r = r') (hu : u = u') :
  carrier_mark C l r u K = carrier_mark C l' r' u' K.
Proof. destruct hl, hr, hu. reflexivity. Defined.
Definition swapped_principal_grid `{Univalence} d :
  principal_axis_mark d UnitsOnRight = principal_axis_mark d UnitsOnLeft.
Proof.
  refine (carrier_mark_reindex _ (@face 16) (cell_dim 16) (region_member (active_target_region d))
    (principal_grid_region 16) _ (block_exchange_equiv 8) @ _).
  apply change_carrier_mark.
  - apply path_forall. intro p. apply path_forall. intro q.
    apply path_universe_uncurried. apply equiv_iff_hprop.
    + intro f. pose proof (block_exchange_face 8 _ _ f) as back.
      change (face (block_exchange 8 (block_exchange 8 p)) (block_exchange 8 (block_exchange 8 q))) in back.
      rewrite (block_exchange_twice 8 p), (block_exchange_twice 8 q) in back. exact back.
    + exact (block_exchange_face 8 p q).
  - apply path_forall. exact (block_exchange_rank 8).
  - apply path_forall. intro p. exact (path_universe_uncurried (actual_axis_membership d p)^-1).
Defined.
Definition carrier_mark_geometry (s : CarrierMarkedGrid (@face 16)) :
  CollageGeometry s.1.1 (grid_cell 16) :=
  {| coll_pr := marked_proper s.1; coll_le := fst (fst s.1.2); coll_weak := marked_weak s.1;
     coll_rank := snd (fst s.1.2); coll_tf := @proper_face 16; coll_tl := @face 16;
     coll_tw := grid_weaken 16; coll_dim := cell_dim 16; coll_target := s.2 |}.
Definition carrier_mark_region (s : CarrierMarkedGrid (@face 16)) := snd s.1.2.
Definition carrier_mark_co8 (s : CarrierMarkedGrid (@face 16)) X :=
  cochain8 (marked_proper s.1) (fst (fst s.1.2)) (marked_weak s.1) (snd (fst s.1.2)) (carrier_mark_region s) X.
Definition principal_axis_move8 `{Univalence} d X := equiv_path _ _
  (ap (fun s => carrier_mark_co8 s X) (swapped_principal_grid d)).
