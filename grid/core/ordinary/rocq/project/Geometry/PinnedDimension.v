(** Rank bounds count free axes, not the size of the ambient mesh. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.RegionCovers Geometry.WallUnions
  Geometry.GridRectangles Geometry.GridBlocks Geometry.GridDimension
  Geometry.PinnedRectangles Geometry.PinnedCharts.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Definition fixed_segment_dimension point (s : Segment) (h : in_bounds s (point,point))
  : segment_dim s = 0.
Proof.
  destruct s as [a []]; [|reflexivity].
  exact (Empty_rec (lt_irrefl a (leq_trans (snd h) (fst h)))).
Defined.

Definition pattern_grid_dimension top n : forall (modes : GridAxisPattern n)
  (p : grid_cell n), in_box n p (pattern_box top n modes) ->
    cell_dim n p <= pattern_dimension n modes.
Proof.
  induction n as [|n IH]; intros modes p box; [exact _|].
  destruct modes as [mode tail], p as [s p]. destruct mode as [|point].
  - exact (nat_add_monotone (segment_dimension_bound s) (IH tail p (snd box))).
  - change (segment_dim s + cell_dim n p <= pattern_dimension n tail).
    rewrite (fixed_segment_dimension point s (fst box)). exact (IH tail p (snd box)).
Defined.

Section Boundary.
  Context {C : Type0} (F : C -> C -> Type0) (top : nat).
  Definition pattern_boundary_dimension n : forall (modes : GridAxisPattern n)
    (a : C -> grid_cell n) (f : respects F n a) p,
    in_box n (a p) (pattern_box top n modes) ->
    region_member (wall_support F (pattern_walls F top n modes a f)) p ->
    cell_dim n (a p) < pattern_dimension n modes.
  Proof.
    induction n as [|n IH]; intros modes a f p box wall; [exact (Empty_rec wall)|].
    destruct modes as [mode modes]. destruct mode as [|point].
    - destruct (union_read F p wall) as [rest|high].
      + destruct (union_read F p rest) as [tail|low].
        * refine (lt_leq_lt_trans
            (nat_add_monotone (segment_dimension_bound (fst (a p))) (leq_refl _)) _).
          exact (nat_add_l_strictly_monotone 1
            (IH modes (fun q => snd (a q)) (fun q r h => snd (f q r h)) p (snd box) tail)).
        * change (segment_dim (fst (a p)) + cell_dim n (snd (a p)) < S (pattern_dimension n modes)).
          rewrite (low_wall_dimension (fst (a p)) low).
          exact (leq_succ (pattern_grid_dimension top n modes (snd (a p)) (snd box))).
      + change (segment_dim (fst (a p)) + cell_dim n (snd (a p)) < S (pattern_dimension n modes)).
        rewrite (high_wall_dimension top (fst (a p)) (fst box) high).
        exact (leq_succ (pattern_grid_dimension top n modes (snd (a p)) (snd box))).
    - change (segment_dim (fst (a p)) + cell_dim n (snd (a p)) < pattern_dimension n modes).
      rewrite (fixed_segment_dimension point (fst (a p)) (fst box)).
      exact (IH modes (fun q => snd (a q)) (fun q r h => snd (f q r h)) p (snd box) wall).
  Defined.
End Boundary.

Definition pinned_sphere_dimension n top modes d (active : pattern_dimension n modes <= S d) p
  (h : region_member (pinned_cube_boundary n top modes) p) : cell_dim n p <= d :=
  leq_pred' (lt_lt_leq_trans
    (pattern_boundary_dimension (@face n) top n modes idmap (fun _ _ r => r) p (fst h) (snd h)) active).

Definition pinned_product_dimension n m top lmode rmode d e
  (left : pattern_dimension n lmode <= S d) (right : pattern_dimension m rmode <= S e) p
  (h : region_member (pinned_product_boundary n m top lmode rmode) p)
  : cell_dim (n+m) p <= d+e.
Proof.
  rewrite (block_dimensions n m p).
  pose (box := fst (join_blocks_membership n m p
    (pattern_box top n lmode) (pattern_box top m rmode)) (fst (fst h))).
  apply nat_add_monotone.
  - exact (leq_pred' (lt_lt_leq_trans
      (pattern_boundary_dimension (@face (n+m)) top n lmode
        (first_block n m) (first_block_face n m) p (fst box) (snd (fst h))) left)).
  - exact (leq_pred' (lt_lt_leq_trans
      (pattern_boundary_dimension (@face (n+m)) top m rmode
        (second_block n m) (second_block_face n m) p (snd box) (snd h)) right)).
Defined.

