(** The singleton wall lists and signed face witnesses for scalar corners. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridBlocks Cochains.RegionCovers Geometry.WallUnions
  Geometry.GridRectangles Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.ActiveGrid Cochains.RealCorners.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.
Local Notation F := (@face 16).

Definition real_left_facet := coordinate_wall F 127 (fun p => fst (first_block 8 8 p))
  (fun _ _ h => fst (first_block_face 8 8 _ _ h)).
Definition real_right_facet := coordinate_wall F 127 (fun p => fst (second_block 8 8 p))
  (fun _ _ h => fst (second_block_face 8 8 _ _ h)).
Definition real_target_facet := coordinate_wall F 127 (fun p : grid_cell 16 => fst p)
  (fun _ _ h => fst h).
Definition real_left_facet_list :
  pinned_left_facets 8 8 127 (active_input_pattern 0) = cons real_left_facet nil := idpath.
Definition real_right_facet_list :
  pinned_right_facets 8 8 127 (active_input_pattern 0) = cons real_right_facet nil := idpath.
Definition real_target_facet_list :
  pinned_cube_facets 16 127 (active_target_pattern 0) = cons real_target_facet nil := idpath.

Definition real_corner_face (f : DisjointRegionPair F) (s : Bool) p :=
  region_member (if s then facet_negative_region F f else facet_positive_region F f) p.
Definition real_left_corner_face b c : real_corner_face real_left_facet b (real_corner b c).
Proof. destruct b; exact (leq_refl _). Defined.
Definition real_right_corner_face b c : real_corner_face real_right_facet c (real_corner b c).
Proof. destruct c; exact (leq_refl _). Defined.
Definition real_target_corner_face b : real_corner_face real_target_facet b (real_corner b true).
Proof. destruct b; exact (leq_refl _). Defined.
