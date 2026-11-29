(** Finite unit slices in the same pinned product used by the sphere charts.
    A face of a free axis supplies a wall witness.  Fixed axes contribute
    no witnesses, including the coordinates fixed at the midpoint. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.RegionCovers Geometry.WallUnions
  Geometry.GridRectangles Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.ActiveGrid.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Fixpoint pattern_flank top n : GridAxisPattern n -> grid_cell n -> Type0 :=
  match n with
  | O => fun _ _ => Empty
  | S k => fun modes p =>
      let tail := pattern_flank top k (snd modes) (snd p) in
      match fst modes with
      | FixedAxis _ => tail
      | FreeAxis => (tail + (segment_hi (fst p) <= 0)%nat) + (S top <= segment_lo (fst p))%nat
      end
  end.

Definition pattern_wall_membership {C : Type0} (F : C -> C -> Type0) top n :
  forall (modes : GridAxisPattern n) (a : C -> grid_cell n) (f : respects F n a) p,
    region_member (wall_support F (pattern_walls F top n modes a f)) p
      <-> pattern_flank top n modes (a p).
Proof.
  induction n as [|n IH]; intros modes a f p; [split; exact idmap|].
  destruct modes as [mode modes]. pose (tail := IH modes (fun q => snd (a q))
    (fun q r h => snd (f q r h)) p).
  destruct mode as [|point]; [|exact tail].
  split.
  - intro wall. destruct (union_read F p wall) as [rest|hi]; [|exact (inr hi)].
    destruct (union_read F p rest) as [w|lo];
      [exact (inl (inl (fst tail w)))|exact (inl (inr lo))].
  - intros [[w|lo]|hi]; apply (union_mark F p).
    + left. apply (union_mark F p). left. exact (snd tail w).
    + left. apply (union_mark F p). right. exact lo.
    + right. exact hi.
Defined.

Definition joined_flank top n m : forall (l : GridAxisPattern n) (r : GridAxisPattern m) p,
  pattern_flank top (n+m) (join_blocks n m l r) p ->
    pattern_flank top n l (first_block n m p) + pattern_flank top m r (second_block n m p).
Proof.
  induction n as [|n IH]; intros l r p w; [exact (inr w)|].
  destruct l as [mode l]. destruct mode as [|point].
  - destruct w as [[w|lo]|hi]; [|exact (inl (inl (inr lo)))|exact (inl (inr hi))].
    destruct (IH l r (snd p) w) as [wl|wr]; [exact (inl (inl (inl wl)))|exact (inr wr)].
  - exact (IH l r (snd p) w).
Defined.

Definition joined_pattern_box top n m (l : GridAxisPattern n) (r : GridAxisPattern m) :
  pattern_box top (n+m) (join_blocks n m l r) =
  join_blocks n m (pattern_box top n l) (pattern_box top m r).
Proof.
  induction n as [|n IH]; [reflexivity|].
  exact (ap (fun b => (pattern_bounds top (fst l),b)) (IH (snd l))).
Defined.

Definition active_unit_flank_empty p : pattern_flank 127 8 active_unit_pattern p -> Empty := idmap.

Definition midpoint_box_inside top pin (inside : pin <= S top) n :
  forall free p, in_box n p (pattern_box top n (initial_free_axes n 0 pin)) ->
    in_box n p (pattern_box top n (initial_free_axes n free pin)).
Proof.
  induction n as [|n IH]; intros free p box; [exact tt|].
  destruct free as [|free]; [exact box|].
  exact ((leq_zero_l _,leq_trans (snd (fst box)) inside),IH free (snd p) (snd box)).
Defined.

Definition active_unit_box_inside d p : in_box 8 p (pattern_box 127 8 active_unit_pattern) ->
  in_box 8 p (pattern_box 127 8 (active_input_pattern d)).
Proof.
  intro box. exact ((leq_zero_l _,snd (fst box)),
    midpoint_box_inside 127 64 (_ : 64 <= 128) 7 d (snd p) (snd box)).
Defined.

Definition active_unit_high d p (h : in_box 8 p (pattern_box 127 8 active_unit_pattern)) :
  pattern_flank 127 8 (active_input_pattern d) p := inr (fst (fst h)).

Local Notation first := (first_block 8 8).
Local Notation second := (second_block 8 8).
Local Notation left_wall d p := (pattern_wall_membership (@face 16) 127 8 (active_input_pattern d)
  first (first_block_face 8 8) p).
Local Notation right_wall d p := (pattern_wall_membership (@face 16) 127 8 (active_input_pattern d)
  second (second_block_face 8 8) p).

Definition active_unit_slice_boxes (l r : GridAxisPattern 8) p :
  region_member (pinned_cube_region 16 127 (join_blocks 8 8 l r)) p ->
   in_box 8 (first p) (pattern_box 127 8 l) * in_box 8 (second p) (pattern_box 127 8 r).
Proof.
  intro box. apply (fst (join_blocks_membership 8 8 p _ _)).
  exact (transport (in_box 16 p) (joined_pattern_box 127 8 8 l r) box).
Defined.

Definition active_right_into_product d : region_inclusion (active_target_region d) (active_product_region d).
Proof.
  intros p [box wall].
  destruct (active_unit_slice_boxes (active_input_pattern d) active_unit_pattern p box) as [xl xr].
  pose (w := fst (pattern_wall_membership (@face 16) 127 16 (active_target_pattern d)
    idmap (fun _ _ h => h) p) wall).
  destruct (joined_flank 127 8 8 (active_input_pattern d) active_unit_pattern p w) as [lw|rw];
    [|exact (Empty_rec (active_unit_flank_empty _ rw))].
  exact ((snd (join_blocks_membership 8 8 p _ _) (xl,active_unit_box_inside d _ xr),
    snd (left_wall d p) lw),snd (right_wall d p) (active_unit_high d _ xr)).
Defined.

Definition active_left_into_product d : region_inclusion (active_left_unit_region d) (active_product_region d).
Proof.
  intros p [box wall].
  destruct (active_unit_slice_boxes active_unit_pattern (active_input_pattern d) p box) as [xl xr].
  pose (w := fst (pattern_wall_membership (@face 16) 127 16 (active_left_unit_pattern d)
    idmap (fun _ _ h => h) p) wall).
  destruct (joined_flank 127 8 8 active_unit_pattern (active_input_pattern d) p w) as [lw|rw];
    [exact (Empty_rec (active_unit_flank_empty _ lw))|].
  exact ((snd (join_blocks_membership 8 8 p _ _) (active_unit_box_inside d _ xl,xr),
    snd (left_wall d p) (active_unit_high d _ xl)),snd (right_wall d p) rw).
Defined.


