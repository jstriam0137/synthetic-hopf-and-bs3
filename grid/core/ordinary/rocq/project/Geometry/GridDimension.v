(** Rank bounds for cube boundaries and their products, by coordinate
    induction.  These bounds justify discarding unused cochain levels. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.RegionCovers Geometry.WallUnions
  Geometry.GridRegions Geometry.GridRectangles Geometry.GridBlocks
  Geometry.GridSphereCharts Geometry.GridProductCharts.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Definition segment_dimension_bound (s : Segment) : segment_dim s <= 1.
Proof. destruct s as [a []]; exact _. Defined.

Definition grid_dimension_bound n (p : grid_cell n) : cell_dim n p <= n.
Proof.
  induction n as [|n IH]; [exact _|].
  exact (nat_add_monotone (segment_dimension_bound (fst p)) (IH (snd p))).
Defined.

Definition low_wall_dimension (s : Segment) (h : segment_hi s <= 0)
  : segment_dim s = 0.
Proof.
  destruct s as [a []]; [exact (Empty_rec (not_lt_zero_r a h))|reflexivity].
Defined.

Definition high_wall_dimension (top : nat) (s : Segment)
  (box : in_bounds s (0,S top)) (h : S top <= segment_lo s)
  : segment_dim s = 0.
Proof.
  destruct s as [a []]; [|reflexivity].
  exact (Empty_rec (lt_irrefl a (leq_trans (snd box) h))).
Defined.

Section Boundary.
  Context {C : Type0} (F : C -> C -> Type0) (top : nat).
  Definition coordinate_boundary_dimension n : forall (a : C -> grid_cell n)
    (f : respects F n a) p,
    in_box n (a p) (cube_box top n) ->
    region_member (wall_support F (coordinate_walls F top n a f)) p ->
    cell_dim n (a p) < n.
  Proof.
    induction n as [|n IH]; intros a f p box wall.
    - exact (Empty_rec wall).
    - cbn [coordinate_walls wall_support] in wall.
      destruct (union_read F p wall) as [rest|high].
      + destruct (union_read F p rest) as [tail|low].
        * refine (lt_leq_lt_trans
            (nat_add_monotone (segment_dimension_bound (fst (a p))) (leq_refl _)) _).
          exact (nat_add_l_strictly_monotone 1
            (IH (fun q => snd (a q)) (fun q r h => snd (f q r h)) p (snd box) tail)).
        * change (segment_dim (fst (a p)) + cell_dim n (snd (a p)) < S n).
          rewrite (low_wall_dimension (fst (a p)) low). cbn.
          exact (leq_succ (grid_dimension_bound n (snd (a p)))).
      + change (segment_dim (fst (a p)) + cell_dim n (snd (a p)) < S n).
        rewrite (high_wall_dimension top (fst (a p)) (fst box) high). cbn.
        exact (leq_succ (grid_dimension_bound n (snd (a p)))).
  Defined.
End Boundary.

Definition block_dimensions n m (p : grid_cell (n+m)) :
  cell_dim (n+m) p = cell_dim n (first_block n m p) + cell_dim m (second_block n m p).
Proof.
  induction n as [|n IH]; [reflexivity|].
  cbn. rewrite (IH (snd p)). apply nat_add_assoc.
Defined.

Definition sphere_grid_dimension n top p
  (h : region_member (cube_boundary (S n) top) p)
  : cell_dim (S n) p <= n :=
  leq_pred' (coordinate_boundary_dimension (@face (S n)) top (S n)
    idmap (fun _ _ r => r) p (fst h) (snd h)).

Definition product_grid_dimension n m top p
  (h : region_member (product_boundary_region (S n) (S m) top) p)
  : cell_dim ((S n)+(S m)) p <= n+m.
Proof.
  rewrite (block_dimensions (S n) (S m) p).
  pose (box := fst (join_blocks_membership (S n) (S m) p
    (cube_box top (S n)) (cube_box top (S m))) (fst (fst h))).
  apply nat_add_monotone.
  - exact (leq_pred' (coordinate_boundary_dimension (@face ((S n)+(S m))) top (S n)
      (first_block (S n) (S m)) (first_block_face (S n) (S m)) p (fst box) (snd (fst h)))).
  - exact (leq_pred' (coordinate_boundary_dimension (@face ((S n)+(S m))) top (S m)
      (second_block (S n) (S m)) (second_block_face (S n) (S m)) p (snd box) (snd h))).
Defined.

