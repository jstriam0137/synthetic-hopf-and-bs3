(** Recover coordinatewise box inclusion and intrinsic box rank from the
    semantic membership statements already supplied by carrier geometry. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes.
Require Import QuaternionicProjectiveStage2.AssociatorComparisonBoxes.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Fixpoint comparison_box_corner (upper : Bool) (n : nat)
  : grid_box n -> grid_cell n
  := match n with
     | O => fun _ => tt
     | S m => fun r =>
         ((if upper then snd (fst r) else fst (fst r), false),
          comparison_box_corner upper m (snd r))
     end.

Definition comparison_box_corner_inside upper n (r : grid_box n)
  (valid : valid_box n r) : in_box n (comparison_box_corner upper n r) r.
Proof.
  revert r valid; induction n as [|n IH]; intros r valid.
  - exact tt.
  - split.
    + destruct upper; cbn; exact (fst valid,leq_refl _) ||
        exact (leq_refl _,fst valid).
    + exact (IH (snd r) (snd valid)).
Defined.

Definition comparison_box_le_from_corners n (r s : grid_box n)
  (lo : in_box n (comparison_box_corner false n r) s)
  (hi : in_box n (comparison_box_corner true n r) s)
  : comparison_box_le n r s.
Proof.
  revert r s lo hi; induction n as [|n IH]; intros r s lo hi.
  - exact tt.
  - exact ((fst (fst lo),snd (fst hi)),
      IH (snd r) (snd s) (snd lo) (snd hi)).
Defined.

Definition comparison_box_le_from_inclusion n (r s : grid_box n)
  (valid : valid_box n r)
  (inside : forall p, in_box n p r -> in_box n p s)
  : comparison_box_le n r s
  := comparison_box_le_from_corners n r s
      (inside _ (comparison_box_corner_inside false n r valid))
      (inside _ (comparison_box_corner_inside true n r valid)).

Definition comparison_maximal_segment (r : Bounds) : Segment
  := (fst r, if dec (fst r = snd r) then false else true).

Definition comparison_maximal_segment_inside (r : Bounds)
  (valid : fst r <= snd r)
  : in_bounds (comparison_maximal_segment r) r.
Proof.
  destruct r as [a b].
  change (in_bounds (a, if dec (a = b) then false else true) (a,b)).
  destruct (dec (a = b)) as [e|ne].
  - destruct e; exact (leq_refl _,leq_refl _).
  - split; [exact (leq_refl _)|].
    destruct (equiv_leq_lt_or_eq valid) as [lt|eq].
    + exact lt.
    + exact (Empty_rec (ne eq)).
Defined.

Definition comparison_maximal_segment_rank (r : Bounds)
  : segment_dim (comparison_maximal_segment r) = comparison_bounds_rank r.
Proof.
  unfold comparison_maximal_segment, comparison_bounds_rank.
  destruct (dec (fst r = snd r)); reflexivity.
Defined.

Fixpoint comparison_maximal_cell (n : nat) : grid_box n -> grid_cell n
  := match n with
     | O => fun _ => tt
     | S m => fun r => (comparison_maximal_segment (fst r),
         comparison_maximal_cell m (snd r))
     end.

Definition comparison_maximal_cell_inside n (r : grid_box n)
  (valid : valid_box n r) : in_box n (comparison_maximal_cell n r) r.
Proof.
  revert r valid; induction n as [|n IH]; intros r valid.
  - exact tt.
  - exact (comparison_maximal_segment_inside (fst r) (fst valid),
      IH (snd r) (snd valid)).
Defined.

Definition comparison_maximal_cell_rank n (r : grid_box n)
  : cell_dim n (comparison_maximal_cell n r) = comparison_box_rank n r.
Proof.
  revert r; induction n as [|n IH]; intro r.
  - reflexivity.
  - exact (ap011 (fun x y : nat => (x+y)%nat) (comparison_maximal_segment_rank (fst r))
      (IH (snd r))).
Defined.

Definition comparison_box_rank_bound n (r : grid_box n)
  (valid : valid_box n r) (d : nat)
  (bound : forall p, in_box n p r -> cell_dim n p <= d)
  : comparison_box_rank n r <= d
  := transport (fun k => k <= d) (comparison_maximal_cell_rank n r)
      (bound _ (comparison_maximal_cell_inside n r valid)).

Print Assumptions comparison_box_le_from_inclusion.
Print Assumptions comparison_box_rank_bound.
