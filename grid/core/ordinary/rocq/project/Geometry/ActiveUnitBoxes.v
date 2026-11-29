(** The two unit boxes and the nested walls used by the product chart.
    Pinned-box and block presentations are related on actual memberships. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridBlocks Geometry.GridRectangles
  Geometry.GridRegions Cochains.RegionCovers Geometry.WallUnions Geometry.DoubleWallModel
  Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.ActiveGrid Geometry.ActiveUnitInclusions.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Definition inject_first_flank top n m : forall (l : GridAxisPattern n) (r : GridAxisPattern m) p,
  pattern_flank top n l (first_block n m p) -> pattern_flank top (n+m) (join_blocks n m l r) p.
Proof.
  induction n as [|n IH]; intros l r p w; [exact (Empty_rec w)|].
  destruct l as [mode l]. destruct mode as [|point].
  - destruct w as [[w|lo]|hi]; [exact (inl (inl (IH l r (snd p) w)))|exact (inl (inr lo))|exact (inr hi)].
  - exact (IH l r (snd p) w).
Defined.

Definition inject_second_flank top n m : forall (l : GridAxisPattern n) (r : GridAxisPattern m) p,
  pattern_flank top m r (second_block n m p) -> pattern_flank top (n+m) (join_blocks n m l r) p.
Proof.
  induction n as [|n IH]; intros l r p w; [exact w|].
  destruct l as [mode l]. destruct mode as [|point].
  - exact (inl (inl (IH l r (snd p) w))).
  - exact (IH l r (snd p) w).
Defined.

Local Notation F := (@face 16).
Local Notation unitpat := active_unit_pattern.
Local Notation pat := active_input_pattern.
Local Notation blocks l r := (pinned_product_region 8 8 127 l r).
Local Notation boundary := (wall_region F).
Local Notation leftwalls d := (pinned_left_facets 8 8 127 (pat d)).
Local Notation rightwalls d := (pinned_right_facets 8 8 127 (pat d)).

Definition active_inner_region d := boundary (leftwalls d) (blocks (pat d) (pat d)).
Definition active_right_unit_box d := blocks (pat d) unitpat.
Definition active_left_unit_box d := blocks unitpat (pat d).

Definition active_right_box_inside d : region_inclusion (active_right_unit_box d) (blocks (pat d) (pat d)).
Proof.
  intros p box. destruct (fst (join_blocks_membership 8 8 p _ _) box) as [xl xr].
  exact (snd (join_blocks_membership 8 8 p _ _) (xl,active_unit_box_inside d _ xr)).
Defined.
Definition active_left_box_inside d : region_inclusion (active_left_unit_box d) (blocks (pat d) (pat d)).
Proof.
  intros p box. destruct (fst (join_blocks_membership 8 8 p _ _) box) as [xl xr].
  exact (snd (join_blocks_membership 8 8 p _ _) (active_unit_box_inside d _ xl,xr)).
Defined.
Definition active_left_box_high d p (h : region_member (active_left_unit_box d) p) :
  128 <= segment_lo (fst (first_block 8 8 p)) :=
  fst (fst (fst (fst (join_blocks_membership 8 8 p _ _) h))).
Definition active_right_box_high d p (h : region_member (active_target_region d) p) :
  128 <= segment_lo (fst (second_block 8 8 p)) :=
  fst (fst (snd (active_unit_slice_boxes (pat d) unitpat p (fst h)))).

Definition active_left_box_into_inner d : region_inclusion (active_left_unit_box d) (active_inner_region d) :=
  fun p h => (active_left_box_inside d p h,
    snd (pattern_wall_membership F 127 8 (pat d) (first_block 8 8) (first_block_face 8 8) p)
      (inr (active_left_box_high d p h))).
Definition active_target_into_inner d : region_inclusion (active_target_region d) (active_inner_region d) :=
  fun p h => fst (active_right_into_product d p h).

Local Definition split_box l r p : region_member (pinned_cube_region 16 127 (join_blocks 8 8 l r)) p
  = region_member (blocks l r) p :=
  ap (in_box 16 p) (joined_pattern_box 127 8 8 l r).

Definition right_unit_into_block_walls d :
  region_inclusion (active_target_region d) (boundary (leftwalls d) (active_right_unit_box d)).
Proof.
  intros p [box side]. exact (equiv_path _ _ (split_box (pat d) unitpat p) box,
    snd (active_target_into_inner d p (box,side))).
Defined.
Definition right_unit_from_block_walls d :
  region_inclusion (boundary (leftwalls d) (active_right_unit_box d)) (active_target_region d).
Proof.
  intros p [box side]. split; [exact (equiv_path _ _ (split_box (pat d) unitpat p)^ box)|].
  apply (snd (pattern_wall_membership F 127 16 (active_target_pattern d) idmap (fun _ _ h => h) p)).
  apply (inject_first_flank 127 8 8 (pat d) unitpat p). exact (fst (pattern_wall_membership F 127 8 (pat d)
    (first_block 8 8) (first_block_face 8 8) p) side).
Defined.

Definition left_unit_into_block_walls d :
  region_inclusion (active_left_unit_region d) (boundary (rightwalls d) (active_left_unit_box d)).
Proof.
  intros p [box side]. exact (equiv_path _ _ (split_box unitpat (pat d) p) box,
    snd (active_left_into_product d p (box,side))).
Defined.
Definition left_unit_from_block_walls d :
  region_inclusion (boundary (rightwalls d) (active_left_unit_box d)) (active_left_unit_region d).
Proof.
  intros p [box side]. split; [exact (equiv_path _ _ (split_box unitpat (pat d) p)^ box)|].
  apply (snd (pattern_wall_membership F 127 16 (active_left_unit_pattern d) idmap (fun _ _ h => h) p)).
  apply (inject_second_flank 127 8 8 unitpat (pat d) p). exact (fst (pattern_wall_membership F 127 8 (pat d)
    (second_block 8 8) (second_block_face 8 8) p) side).
Defined.

Local Notation solid X := (solid_clips (@proper_face 16) F (grid_weaken 16) (cell_dim 16) X).
Definition active_right_box_rectangles `{Funext} d (X : Type0) :
  solid X (leftwalls d) (active_right_unit_box d) :=
  pinned_product_rectangles 8 8 127 (pat d) unitpat (_ : 16 < 17) X.
Definition active_left_box_rectangles `{Funext} d (X : Type0) :
  solid X (rightwalls d) (active_left_unit_box d) :=
  pinned_product_rectangles 8 8 127 unitpat (pat d) (_ : 16 < 17) X.


