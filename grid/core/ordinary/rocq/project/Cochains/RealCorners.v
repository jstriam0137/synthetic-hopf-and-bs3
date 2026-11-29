(** The four scalar corners of the actual sixteen-axis input grid.
    True denotes the high arithmetic facet at coordinate 128. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From SyntheticHopf Require Import Geometry.GridBoxes Algebra.CoordinateScalars Algebra.OctonionNorm Geometry.Cells Geometry.GridCharts
  Cochains.RegionCovers Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.ActiveGrid Geometry.ActiveUnitInclusions Geometry.ActiveSigns Algebra.FiniteAlgebra
  Carriers.ArithmeticCarrier Algebra.AlgebraUnitSectors Spheres.SignControl.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Definition real_node (b : Bool) := if b then 128 else 0.
Definition real_block (b : Bool) : grid_cell 8 := ((real_node b,false),constant_grid 7 64).
Definition real_corner (b c : Bool) : grid_cell 16 := join_blocks 8 8 (real_block b) (real_block c).
Definition real_corner_rank b c : cell_dim 16 (real_corner b c) = 0 := idpath.
Definition real_block_in b : in_box 8 (real_block b) (pattern_box 127 8 (active_input_pattern 0)).
Proof. apply in_box8_from. intros []; destruct b; exact (_,_). Defined.
Definition real_high_in : in_box 8 (real_block true) (pattern_box 127 8 active_unit_pattern).
Proof. apply in_box8_from. intros []; exact (_,_). Defined.
Definition real_flank b : pattern_flank 127 8 (active_input_pattern 0) (real_block b).
Proof. destruct b; [exact (inr (leq_refl _))|exact (inl (inr (leq_refl _)))]. Defined.
Definition real_corner_source b c : region_member (active_product_region 0) (real_corner b c).
Proof.
  split; [split|].
  - exact (snd (join_blocks_membership 8 8 (real_corner b c) _ _) (real_block_in b,real_block_in c)).
  - exact (snd (pattern_wall_membership (@face 16) 127 8 (active_input_pattern 0)
      (first_block 8 8) (first_block_face 8 8) (real_corner b c)) (real_flank b)).
  - exact (snd (pattern_wall_membership (@face 16) 127 8 (active_input_pattern 0)
      (second_block 8 8) (second_block_face 8 8) (real_corner b c)) (real_flank c)).
Defined.

Definition real_signed_output `{Funext} b c : region_member (output_region RealAlgebra (real_corner b c))
  (real_corner (sign_product b c) true).
Proof.
  apply (snd (output_spec RealAlgebra _ _)). split; [apply real_block_in|].
  split; [exact real_high_in|].
  intros i active s sign. destruct i; try discriminate active.
  pose (test := sign _ _ (lower_is_vertex (real_block b)) (lower_is_vertex (real_block c))).
  destruct b,c,s; first [exact (leq_refl _) | exact (Empty_rec test)].
Defined.
Definition real_corner_target `{Funext} b : region_member (active_target_region 0) (real_corner b true) :=
  output_image RealAlgebra (real_corner true b) (real_corner_source true b) _ (real_signed_output true b).
