(** The two actual pinned slices force the fixed factor to the arithmetic unit.
    The labels on either slice are exactly the coordinate sign tests on
    the moving factor. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm Geometry.Cells Geometry.GridBoxes Geometry.GridCharts
  Cochains.RegionCovers Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.ActiveGrid Geometry.ActiveUnitInclusions Geometry.ActiveSigns Algebra.FiniteAlgebra.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope type_scope.

Definition fixed_coordinate k (s : Segment) : in_bounds s (k,k) -> s = (k,false).
Proof.
  destruct s as [n []]; intros [lo hi]; cbn in *.
  - exact (Empty_rec (lt_irrefl _ (leq_trans hi lo))).
  - exact (ap (fun m => (m,false)) (leq_antisym hi lo)).
Defined.

Fixpoint constant_grid (n k : nat) : grid_cell n :=
  match n with O => tt | S m => ((k,false),constant_grid m k) end.

Definition all_pinned n k p :
  in_box n p (pattern_box 127 n (initial_free_axes n 0 k)) -> p = constant_grid n k.
Proof.
  induction n as [|n IH]; [destruct p; reflexivity|].
  intros [h t]. exact (path_prod' (fixed_coordinate k _ h) (IH (snd p) t)).
Defined.
Definition unit_box_cell p (h : in_box 8 p (pattern_box 127 8 active_unit_pattern)) : p = unit_cell :=
  path_prod' (fixed_coordinate 128 _ (fst h)) (all_pinned 7 64 _ (snd h)).

Local Notation leftCell := (first_block 8 8).
Local Notation rightCell := (second_block 8 8).
Definition mesh_facet (p : grid_cell 8) i (s : Bool) : Type0 :=
  if s then 128 <= segment_lo (component8 p i) else segment_hi (component8 p i) <= 0.

Definition facet_coordinate_sign p i s (inside : mesh_in_range p) (w : mesh_facet p i s) :
  coordinate_sign p i s.
Proof.
  intros v hv; destruct s.
  - rewrite (leq_antisym (leq_trans (snd (hv i)) (inside i)) (leq_trans w (fst (hv i)))).
    exact tt.
  - rewrite (leq_antisym (leq_trans (snd (hv i)) w) (leq_zero_l _)). exact tt.
Defined.

Definition left_sector_labels `{Funext} d p (h : region_member (active_left_unit_region d) p) i s :
  cell_sign (leftCell p) (rightCell p) i s <-> coordinate_sign (rightCell p) i s.
Proof.
  destruct (active_unit_slice_boxes active_unit_pattern (active_input_pattern d) p (fst h)) as [u b].
  rewrite (unit_box_cell _ u). apply unit_chart_left.
Defined.
Definition right_sector_labels `{Funext} d p (h : region_member (active_target_region d) p) i s :
  cell_sign (leftCell p) (rightCell p) i s <-> coordinate_sign (leftCell p) i s.
Proof.
  destruct (active_unit_slice_boxes (active_input_pattern d) active_unit_pattern p (fst h)) as [b u].
  rewrite (unit_box_cell _ u). apply unit_chart_right.
Defined.

Definition left_sector_facet `{Funext} d p (h : region_member (active_left_unit_region d) p) i s :
  mesh_facet (rightCell p) i s -> cell_sign (leftCell p) (rightCell p) i s.
Proof.
  intro w. apply (snd (left_sector_labels d p h i s)).
  refine (facet_coordinate_sign _ _ _ (active_mesh_range d _ _) w).
  exact (snd (active_unit_slice_boxes active_unit_pattern (active_input_pattern d) p (fst h))).
Defined.
Definition right_sector_facet `{Funext} d p (h : region_member (active_target_region d) p) i s :
  mesh_facet (leftCell p) i s -> cell_sign (leftCell p) (rightCell p) i s.
Proof.
  intro w. apply (snd (right_sector_labels d p h i s)).
  refine (facet_coordinate_sign _ _ _ (active_mesh_range d _ _) w).
  exact (fst (active_unit_slice_boxes (active_input_pattern d) active_unit_pattern p (fst h))).
Defined.


