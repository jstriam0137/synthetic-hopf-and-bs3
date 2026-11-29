(** The arithmetic cell chart applies to the same pinned product as the
    ordinary sphere chart. Only free axes contribute boundary witnesses. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int Classes.theory.rings.
From SyntheticHopf Require Import Geometry.GridBoxes Algebra.CoordinateScalars Algebra.OctonionNorm Geometry.Cells Geometry.GridCharts
  Cochains.RegionCovers Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.ActiveGrid Geometry.ActiveUnitInclusions.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Fixpoint grid_lookup {A : Type0} (n : nat) (fallback : A) (v : grid_vector A n) (k : nat) : A :=
  match n as t return grid_vector A t -> A with
  | O => fun _ => fallback
  | S t => fun w => match k with O => fst w | S j => grid_lookup t fallback (snd w) j end
  end v.

Definition axis_index (i : Axis) : nat :=
  match i with R0=>0 | R1=>1 | R2=>2 | R3=>3 | R4=>4 | R5=>5 | R6=>6 | R7=>7 end.
Definition index_axis (k : nat) : Axis :=
  match k with 0=>R0 | 1=>R1 | 2=>R2 | 3=>R3 | 4=>R4 | 5=>R5 | 6=>R6 | _=>R7 end.
Definition roundtrip_index k (h : k < 8) : axis_index (index_axis k) = k.
Proof.
  do 8 (destruct k as [|k]; [reflexivity|]).
  do 8 (apply leq_pred' in h).
  exact (Empty_rec (lt_irrefl 0 (leq_trans (leq_succ (leq_zero_l k)) h))).
Defined.

Definition component_lookup {A : Type0} (a : A) (v : grid_vector A 8) i :
  component8 v i = grid_lookup 8 a v (axis_index i).
Proof. destruct v as [v0 [v1 [v2 [v3 [v4 [v5 [v6 [v7 t]]]]]]]]. destruct i; reflexivity. Defined.

Local Notation segment := (0,false).
Definition mesh_pattern_bound n free p (h : in_box n p (pattern_box 127 n (initial_free_axes n free 64))) :
  forall k, k < n -> segment_hi (grid_lookup n segment p k) <= 128.
Proof.
  revert free p h. induction n as [|n IH]; intros free p h k bound.
  - exact (Empty_rec (lt_irrefl 0 (leq_trans (leq_succ (leq_zero_l k)) bound))).
  - destruct free as [|free], k as [|k].
    + exact (leq_trans (snd (fst h)) (_ : 64 <= 128)).
    + exact (IH 0 (snd p) (snd h) k (leq_pred' bound)).
    + exact (snd (fst h)).
    + exact (IH free (snd p) (snd h) k (leq_pred' bound)).
Defined.

Definition pinned_flank_index top n : forall (modes : GridAxisPattern n) p,
  pattern_flank top n modes p ->
  {k : nat & (k < n) * ((segment_hi (grid_lookup n segment p k) <= 0) +
                         (S top <= segment_lo (grid_lookup n segment p k)))}.
Proof.
  induction n as [|n IH]; intros modes p w; [exact (Empty_rec w)|].
  destruct modes as [mode modes]. destruct mode.
  - destruct w as [[tail|lo]|hi].
    + destruct (IH modes (snd p) tail) as [k [h t]]. exact (S k; (leq_succ h,t)).
    + exact (0; (leq_succ (leq_zero_l _),inl lo)).
    + exact (0; (leq_succ (leq_zero_l _),inr hi)).
  - destruct (IH modes (snd p) w) as [k [h t]]. exact (S k; (leq_succ h,t)).
Defined.

Definition active_mesh_range d p (h : in_box 8 p (pattern_box 127 8 (active_input_pattern d))) :
  mesh_in_range p.
Proof.
  intro i. rewrite (component_lookup segment p i).
  apply (mesh_pattern_bound 8 (S d) p h). destruct i; exact _.
Defined.
Definition active_mesh_wall d p (h : mesh_in_range p) (w : pattern_flank 127 8 (active_input_pattern d) p) :
  touches_wall p.
Proof.
  destruct (pinned_flank_index 127 8 _ p w) as [k [bound flank]].
  exists (index_axis k). pose proof (h (index_axis k)) as upper.
  rewrite (component_lookup segment p (index_axis k)), (roundtrip_index k bound) in upper |- *.
  destruct flank as [lo|hi].
  - left. exact (leq_antisym lo (leq_zero_l _)).
  - right. exact (leq_antisym (leq_trans (segment_bounds _) upper) hi).
Defined.

Local Notation l := (first_block 8 8).
Local Notation r := (second_block 8 8).
Local Notation pattern := active_input_pattern.
Definition active_cell_chart d p (u : region_member (active_product_region d) p) :
  {i : Axis & {b : Bool & cell_sign (l p) (r p) i b}}.
Proof.
  destruct u as [[box wl] wr].
  destruct (fst (join_blocks_membership 8 8 p _ _) box) as [bl br].
  pose (hl := active_mesh_range d _ bl). pose (hr := active_mesh_range d _ br).
  refine (cell_chart _ _ hl hr (active_mesh_wall d _ hl _) (active_mesh_wall d _ hr _)).
  - exact (fst (pattern_wall_membership (@face 16) 127 8 (pattern d) l (first_block_face 8 8) p) wl).
  - exact (fst (pattern_wall_membership (@face 16) 127 8 (pattern d) r (second_block_face 8 8) p) wr).
Defined.

