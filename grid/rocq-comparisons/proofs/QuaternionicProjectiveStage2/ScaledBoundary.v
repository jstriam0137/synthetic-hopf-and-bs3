(** Subdivision preserves membership in a cubical sphere boundary.
    The proof is coordinatewise and keeps ordinary incidence witnesses. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridRegions
  Geometry.GridRectangles Geometry.GridSphereCharts Geometry.WallUnions
  Geometry.PinnedRectangles Geometry.ActiveUnitInclusions Cochains.RegionCovers.
From QuaternionicProjectiveStage2 Require Import AssociatorComparisonBoxes.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Fixpoint all_free_pattern (n : nat) : GridAxisPattern n :=
  match n with 0 => tt | S k => (FreeAxis,all_free_pattern k) end.

Definition scaled_cube_membership K top fine_top n (old fine : grid_cell n)
  (edge : S fine_top = K * S top)
  (old_inside : in_box n old (cube_box top n))
  (scaled : in_box n fine (comparison_scale_box K n (cell_span n old)))
  : in_box n fine (cube_box fine_top n).
Proof.
  revert old fine old_inside scaled; induction n as [|n IH]; intros old fine old_inside scaled.
  - exact tt.
  - split.
    + split; [exact (leq_zero_l _)|].
      change (segment_hi (fst fine) <= S fine_top).
      rewrite edge. exact (leq_trans (snd (fst scaled))
        (nat_mul_l_monotone K (snd (fst old_inside)))).
    + exact (IH (snd old) (snd fine) (snd old_inside) (snd scaled)).
Defined.

Definition scaled_boundary_flank K top fine_top n (old fine : grid_cell n)
  (edge : S fine_top = K * S top)
  (scaled : in_box n fine (comparison_scale_box K n (cell_span n old)))
  (wall : pattern_flank top n (all_free_pattern n) old)
  : pattern_flank fine_top n (all_free_pattern n) fine.
Proof.
  revert old fine scaled wall; induction n as [|n IH]; intros old fine scaled wall.
  - exact wall.
  - destruct wall as [[rest|low]|high].
    + exact (inl (inl (IH (snd old) (snd fine) (snd scaled) rest))).
    + apply inl, inr.
      pose (bound := leq_trans (snd (fst scaled)) (nat_mul_l_monotone K low)).
      rewrite nat_mul_zero_r in bound. exact bound.
    + apply inr. change (S fine_top <= segment_lo (fst fine)). rewrite edge.
      exact (leq_trans (nat_mul_l_monotone K high) (fst (fst scaled))).
Defined.

Definition scaled_sphere3_boundary K top fine_top (old fine : grid_cell 4)
  (edge : S fine_top = K * S top)
  (old_boundary : region_member (cube_boundary 4 top) old)
  (scaled : in_box 4 fine (comparison_scale_box K 4 (cell_span 4 old)))
  : region_member (cube_boundary 4 fine_top) fine.
Proof.
  split.
  - exact (scaled_cube_membership K top fine_top 4 old fine edge (fst old_boundary) scaled).
  - apply (snd (pattern_wall_membership (@face 4) fine_top 4 (all_free_pattern 4)
      idmap (fun _ _ h => h) fine)).
    apply (scaled_boundary_flank K top fine_top 4 old fine edge scaled).
    exact (fst (pattern_wall_membership (@face 4) top 4 (all_free_pattern 4)
      idmap (fun _ _ h => h) old) (snd old_boundary)).
Defined.

Print Assumptions scaled_sphere3_boundary.
