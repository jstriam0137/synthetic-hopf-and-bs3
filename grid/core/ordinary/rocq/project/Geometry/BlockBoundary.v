(** Swapping coordinate blocks carries the entire boundary, including its
    box constraints, to the reversed block pattern. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridBlocks Cochains.RegionCovers
  Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.ActiveGrid Geometry.ActiveUnitInclusions
  Geometry.ActiveUnitBoxes Geometry.BlockExchange.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Section Boundary.
  Context (n top : nat) (l r : GridAxisPattern n).
  Local Notation dim := (n+n).
  Local Notation sw := (block_exchange n).
  Local Notation walls a b := (pinned_cube_boundary dim top (join_blocks n n a b)).
  Local Notation side a b p := (pattern_wall_membership (@face dim) top dim (join_blocks n n a b)
    idmap (fun _ _ h => h) p).
  Definition block_exchange_boundary p : region_member (walls l r) p ->
    region_member (walls r l) (sw p).
  Proof.
    intros [box wall]. split.
    - change (in_box dim (sw p) (pattern_box top dim (join_blocks n n r l))).
      change (in_box dim p (pattern_box top dim (join_blocks n n l r))) in box.
      rewrite joined_pattern_box in box |- *.
      destruct (fst (join_blocks_membership n n p _ _) box) as [a b].
      apply (snd (join_blocks_membership n n (sw p) _ _)).
      unfold block_exchange. rewrite split_join_first, split_join_second. exact (b,a).
    - apply (snd (side r l (sw p))).
      destruct (joined_flank top n n l r p (fst (side l r p) wall)) as [a|b].
      + apply (inject_second_flank top n n r l (sw p)).
        unfold block_exchange. rewrite split_join_second. exact a.
      + apply (inject_first_flank top n n r l (sw p)).
        unfold block_exchange. rewrite split_join_first. exact b.
  Defined.
End Boundary.
Definition block_boundary_equiv n top (l r : GridAxisPattern n) p :
  region_member (pinned_cube_boundary (n+n) top (join_blocks n n l r)) p <~>
  region_member (pinned_cube_boundary (n+n) top (join_blocks n n r l)) (block_exchange n p).
Proof.
  apply equiv_iff_hprop; [apply block_exchange_boundary|]. intro h.
  exact (transport (region_member (pinned_cube_boundary (n+n) top (join_blocks n n l r)))
    (block_exchange_twice n p) (block_exchange_boundary n top r l (block_exchange n p) h)).
Defined.
Definition actual_axis_membership d p : region_member (active_left_unit_region d) p <~>
    region_member (active_target_region d) (block_exchange 8 p) :=
  block_boundary_equiv 8 127 active_unit_pattern (active_input_pattern d) p.
