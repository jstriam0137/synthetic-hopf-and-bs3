(** Local parameter boxes for the interpolation comparison.

    Coordinates are ordered as x[4], y[4], z[4], u[4], t[1].
    Scaling changes the mesh resolution while preserving every pinned
    coordinate.  The ambient mesh has seventeen coordinates, but the
    local boxes have intrinsic dimension at most thirteen.  The existing
    height-seventeen box theorem therefore applies directly. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridBlocks
  Geometry.GridDimension Geometry.GridRegions Cochains.BoxSections.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Definition comparison_scale_bounds (K : nat) (r : Bounds) : Bounds
  := ((K * fst r)%nat, (K * snd r)%nat).

Fixpoint comparison_scale_box (K n : nat) : grid_box n -> grid_box n
  := match n with
     | O => fun _ => tt
     | S m => fun r => (comparison_scale_bounds K (fst r),
         comparison_scale_box K m (snd r))
     end.

Fixpoint comparison_box_le (n : nat) : grid_box n -> grid_box n -> Type
  := match n with
     | O => fun _ _ => Unit
     | S m => fun r s =>
         ((fst (fst s) <= fst (fst r)) * (snd (fst r) <= snd (fst s)))
         * comparison_box_le m (snd r) (snd s)
     end.

Definition comparison_box_le_membership n (r s : grid_box n)
  (h : comparison_box_le n r s) (p : grid_cell n)
  : in_box n p r -> in_box n p s.
Proof.
  revert r s h p; induction n as [|n IH]; intros r s h p hp.
  - exact tt.
  - exact ((leq_trans (fst (fst h)) (fst (fst hp)),
      leq_trans (snd (fst hp)) (snd (fst h))),
      IH (snd r) (snd s) (snd h) (snd p) (snd hp)).
Defined.

Definition comparison_scale_box_monotone K n (r s : grid_box n)
  (h : comparison_box_le n r s)
  : comparison_box_le n (comparison_scale_box K n r)
      (comparison_scale_box K n s).
Proof.
  revert r s h; induction n as [|n IH]; intros r s h.
  - exact tt.
  - exact ((nat_mul_l_monotone K (fst (fst h)),
      nat_mul_l_monotone K (snd (fst h))),
      IH (snd r) (snd s) (snd h)).
Defined.

Definition comparison_cell_span_monotone n (p q : grid_cell n)
  (h : face p q) : comparison_box_le n (cell_span n p) (cell_span n q).
Proof.
  revert p q h; induction n as [|n IH]; intros p q h.
  - exact tt.
  - exact (fst h, IH (snd p) (snd q) (snd h)).
Defined.

Definition comparison_scaled_cell_inclusion K n (p q : grid_cell n)
  (h : face p q) (s : grid_cell n)
  : in_box n s (comparison_scale_box K n (cell_span n p)) ->
    in_box n s (comparison_scale_box K n (cell_span n q))
  := comparison_box_le_membership n _ _
      (comparison_scale_box_monotone K n _ _
        (comparison_cell_span_monotone n p q h)) s.

Definition comparison_scale_box_valid K n (r : grid_box n)
  (h : valid_box n r) : valid_box n (comparison_scale_box K n r).
Proof.
  revert r h; induction n as [|n IH]; intros r h.
  - exact tt.
  - exact (nat_mul_l_monotone K (fst h), IH (snd r) (snd h)).
Defined.

Definition comparison_cell_span_valid n (p : grid_cell n)
  : valid_box n (cell_span n p).
Proof.
  revert p; induction n as [|n IH]; intro p.
  - exact tt.
  - destruct p as [[a b] p]. destruct b; cbn; split;
      exact _ || exact (IH p).
Defined.

Definition comparison_scaled_axis_rank K (p s : Segment)
  (h : in_bounds s (comparison_scale_bounds K (span_of p)))
  : segment_dim s <= segment_dim p.
Proof.
  destruct p as [a []], s as [b []]; cbn in *; try exact _.
  exact (Empty_rec (lt_irrefl b (leq_trans (snd h) (fst h)))).
Defined.

Definition comparison_scaled_cell_rank K n (p s : grid_cell n)
  (h : in_box n s (comparison_scale_box K n (cell_span n p)))
  : cell_dim n s <= cell_dim n p.
Proof.
  revert p s h; induction n as [|n IH]; intros p s h.
  - exact _.
  - exact (nat_add_monotone
      (comparison_scaled_axis_rank K (fst p) (fst s) (fst h))
      (IH (snd p) (snd s) (snd h))).
Defined.

Definition comparison_bounds_rank (r : Bounds) : nat
  := if dec (fst r = snd r) then 0 else 1.

Fixpoint comparison_box_rank (n : nat) : grid_box n -> nat
  := match n with
     | O => fun _ => 0
     | S m => fun r => (comparison_bounds_rank (fst r)
         + comparison_box_rank m (snd r))%nat
     end.

Definition comparison_scaled_bounds_rank K (r : Bounds) (s : Segment)
  (h : in_bounds s (comparison_scale_bounds K r))
  : segment_dim s <= comparison_bounds_rank r.
Proof.
  destruct r as [a b].
  change (segment_dim s <= (if dec (a = b) then 0 else 1)).
  destruct (dec (a = b)) as [e|ne].
  - destruct e. destruct s as [c []]; cbn in *; try exact _.
    exact (Empty_rec (lt_irrefl c (leq_trans (snd h) (fst h)))).
  - exact (segment_dimension_bound s).
Defined.

Definition comparison_scaled_box_rank K n (r : grid_box n) (s : grid_cell n)
  (h : in_box n s (comparison_scale_box K n r))
  : cell_dim n s <= comparison_box_rank n r.
Proof.
  revert r s h; induction n as [|n IH]; intros r s h.
  - exact _.
  - exact (nat_add_monotone
      (comparison_scaled_bounds_rank K (fst r) (fst s) (fst h))
      (IH (snd r) (snd s) (snd h))).
Defined.

Definition comparison_parameter_box (K L : nat)
  (p : grid_cell 12) (inner : grid_box 4) : grid_box 17
  := join_blocks 12 5 (comparison_scale_box K 12 (cell_span 12 p))
      (join_blocks 4 1 (comparison_scale_box K 4 inner) ((0,L),tt)).

Definition comparison_parameter_box_valid K L p inner
  (valid : valid_box 4 inner)
  : valid_box 17 (comparison_parameter_box K L p inner)
  := join_blocks_valid 12 5
      (comparison_scale_box K 12 (cell_span 12 p))
      (join_blocks 4 1 (comparison_scale_box K 4 inner) ((0,L),tt))
      (comparison_scale_box_valid K 12 _ (comparison_cell_span_valid 12 p))
      (join_blocks_valid 4 1 (comparison_scale_box K 4 inner) ((0,L),tt)
        (comparison_scale_box_valid K 4 inner valid) (leq_zero_l L,tt)).

Definition comparison_parameter_monotone K L p q inner outer
  (source : face p q) (target : comparison_box_le 4 inner outer)
  (s : grid_cell 17)
  : in_box 17 s (comparison_parameter_box K L p inner) ->
    in_box 17 s (comparison_parameter_box K L q outer).
Proof.
  intro h.
  destruct (fst (join_blocks_membership 12 5 s _ _) h) as [hp rest].
  destruct (fst (join_blocks_membership 4 1 (second_block 12 5 s) _ _) rest)
    as [hi ht].
  apply (snd (join_blocks_membership 12 5 s _ _)); split.
  - exact (comparison_scaled_cell_inclusion K 12 p q source _ hp).
  - apply (snd (join_blocks_membership 4 1 (second_block 12 5 s) _ _)).
    exact (comparison_box_le_membership 4 _ _
      (comparison_scale_box_monotone K 4 inner outer target) _ hi,ht).
Defined.

Definition comparison_parameter_rank K L p inner
  (source_rank : cell_dim 12 p <= 9)
  (inner_rank : comparison_box_rank 4 inner <= 3)
  (s : grid_cell 17) (h : in_box 17 s (comparison_parameter_box K L p inner))
  : cell_dim 17 s <= 13.
Proof.
  destruct (fst (join_blocks_membership 12 5 s _ _) h) as [hp rest].
  destruct (fst (join_blocks_membership 4 1 (second_block 12 5 s) _ _) rest)
    as [hi ht].
  rewrite (block_dimensions 12 5 s),
    (block_dimensions 4 1 (second_block 12 5 s)).
  exact (nat_add_monotone
    (leq_trans (comparison_scaled_cell_rank K 12 p _ hp) source_rank)
    (nat_add_monotone
      (leq_trans (comparison_scaled_box_rank K 4 inner _ hi) inner_rank)
      (grid_dimension_bound 1 _))).
Defined.

Definition comparison_parameter_solid `{Funext} K L p inner
  (valid : valid_box 4 inner)
  (source_rank : cell_dim 12 p <= 9)
  (inner_rank : comparison_box_rank 4 inner <= 3) (X : Type0)
  : IsEquiv (box_constant 17 (comparison_parameter_box K L p inner) X)
  := solid_box 17 (comparison_parameter_box K L p inner)
      (comparison_parameter_box_valid K L p inner valid)
      (fun s h => lt_leq_lt_trans
        (comparison_parameter_rank K L p inner source_rank inner_rank s h)
        (_ : 13 < 17)) X.

Print Assumptions comparison_parameter_solid.
