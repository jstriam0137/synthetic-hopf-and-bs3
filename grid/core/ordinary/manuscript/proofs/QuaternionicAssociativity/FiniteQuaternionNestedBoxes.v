(** A common point of the two nested *binary* output rectangles is not
    available for every quaternion triple.  The calculation uses the
    mesh at the original radius 64.  It concerns rectangles, not paths. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
Require Import SyntheticHopf.Algebra.CoordinateScalars SyntheticHopf.Algebra.OctonionNorm SyntheticHopf.Geometry.Cells SyntheticHopf.Geometry.GridBoxes SyntheticHopf.Geometry.GridCharts SyntheticHopf.Cochains.RegionCovers SyntheticHopf.Geometry.GridBlocks SyntheticHopf.Geometry.GridRegions SyntheticHopf.Geometry.PinnedRectangles SyntheticHopf.Geometry.PinnedCharts SyntheticHopf.Geometry.ActiveGrid SyntheticHopf.Geometry.ActiveSigns SyntheticHopf.Algebra.FiniteAlgebra SyntheticHopf.Algebra.AlgebraUnitSectors SyntheticHopf.Carriers.ArithmeticCarrier SyntheticHopf.Carriers.CarrierRestrictionData2 SyntheticHopf.Geometry.ActiveUnitInclusions.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope path_scope.

Definition qnode (a b c d : nat) (i : Axis) :=
  match i with R0 => a | R1 => b | R2 => c | R3 => d | _ => 64 end.
Definition qcell (v : Axis -> nat) : grid_cell 8 := pack8 (fun i => (v i,false)).
Definition mesh_point_unique `{Funext} (f v : Axis -> nat)
  (h : mesh_vertex (qcell f) v) : v = f.
Proof.
  apply path_forall. intro i. destruct (h i) as [lo hi].
  unfold qcell in lo,hi. rewrite component_pack8 in lo,hi.
  exact (leq_antisym hi lo).
Defined.

Definition scalar_sign_at_nodes `{Funext} (x y : Axis -> nat) i b
  (h : has_sign b (coord (oct_product integer_ring (vertex_oct x) (vertex_oct y)) i)) :
  cell_sign (qcell x) (qcell y) i b.
Proof.
  intros v w hv hw. rewrite (mesh_point_unique _ _ hv), (mesh_point_unique _ _ hw).
  exact h.
Defined.

(* Centered coordinates are (64,0,0,0), (64,16,16,16), (32,64,0,0). *)
Definition qx := qnode 128 64 64 64.
Definition qy := qnode 128 80 80 80.
Definition qz := qnode 96 128 64 64.
Definition qxy := qnode 128 128 128 128.
Definition qyz := qnode 128 128 128 0.
Definition yzsign (i : Axis) := match i with R3 => false | _ => true end.

Definition inner_xy_signs `{Funext} i (free : algebra_axis QuaternionAlgebra i = FreeAxis) :
  cell_sign (qcell qx) (qcell qy) i true.
Proof. apply scalar_sign_at_nodes. destruct i; try discriminate free; exact tt. Defined.

Definition inner_yz_signs `{Funext} i (free : algebra_axis QuaternionAlgebra i = FreeAxis) :
  cell_sign (qcell qy) (qcell qz) i (yzsign i).
Proof. apply scalar_sign_at_nodes. destruct i; try discriminate free; exact tt. Defined.

Definition left_scalar_negative `{Funext} : cell_sign (qcell qxy) (qcell qz) R0 false :=
  scalar_sign_at_nodes qxy qz R0 false tt.
Definition right_scalar_positive `{Funext} : cell_sign (qcell qx) (qcell qyz) R0 true :=
  scalar_sign_at_nodes qx qyz R0 true tt.

Definition bracket_box `{Funext} (u v : Axis -> nat) :=
  output_region QuaternionAlgebra (join_blocks 8 8 (qcell u) (qcell v)).

Definition binary_node (v w : Axis -> nat) := join_blocks 8 8 (qcell v) (qcell w).
Definition inner_target (v : Axis -> nat) := join_blocks 8 8 (qcell v) unit_cell.
Local Opaque output_region output_spec.

Definition xy_source : region_member (active_product_region 3) (binary_node qx qy).
Proof.
  split; [split|].
  - apply (snd (join_blocks_membership 8 8 _ _ _)); split;
      apply in_box8_from; intros []; exact (_,_).
  - apply (snd (pattern_wall_membership (@face 16) 127 8 (active_input_pattern 3)
      (first_block 8 8) (first_block_face 8 8) _)). exact (inr (leq_refl _)).
  - apply (snd (pattern_wall_membership (@face 16) 127 8 (active_input_pattern 3)
      (second_block 8 8) (second_block_face 8 8) _)). exact (inr (leq_refl _)).
Defined.

Definition yz_source : region_member (active_product_region 3) (binary_node qy qz).
Proof.
  split; [split|].
  - apply (snd (join_blocks_membership 8 8 _ _ _)); split;
      apply in_box8_from; intros []; exact (_,_).
  - apply (snd (pattern_wall_membership (@face 16) 127 8 (active_input_pattern 3)
      (first_block 8 8) (first_block_face 8 8) _)). exact (inr (leq_refl _)).
  - apply (snd (pattern_wall_membership (@face 16) 127 8 (active_input_pattern 3)
      (second_block 8 8) (second_block_face 8 8) _)). exact (inl (inl (inr (leq_refl _)))).
Defined.

Definition xy_target_inside `{Funext} : region_member (bracket_box qx qy) (inner_target qxy).
Proof.
  refine (snd (output_spec QuaternionAlgebra (binary_node qx qy) (inner_target qxy)) _).
  split.
  - apply in_box8_from; intros []; exact (_,_).
  - split; [apply in_box8_from; intros []; exact (_,_)|].
    intros i free b h. pose proof (h _ _ (lower_is_vertex _) (lower_is_vertex _)) as k.
    destruct i,b; try discriminate free; first [exact (leq_refl _) | exact (Empty_rec k)].
Defined.

Definition yz_target_inside `{Funext} : region_member (bracket_box qy qz) (inner_target qyz).
Proof.
  refine (snd (output_spec QuaternionAlgebra (binary_node qy qz) (inner_target qyz)) _).
  split.
  - apply in_box8_from; intros []; exact (_,_).
  - split; [apply in_box8_from; intros []; exact (_,_)|].
    intros i free b h. pose proof (h _ _ (lower_is_vertex _) (lower_is_vertex _)) as k.
    destruct i,b; try discriminate free; first [exact (leq_refl _) | exact (Empty_rec k)].
Defined.

Definition outer_binary_rectangles_disjoint `{Funext} (p : grid_cell 16)
  (hl : region_member (bracket_box qxy qz) p)
  (hr : region_member (bracket_box qx qyz) p) : Empty.
Proof.
  pose (negative := snd (snd (fst (output_spec QuaternionAlgebra _ p) hl))
     R0 idpath false left_scalar_negative).
  pose (positive := snd (snd (fst (output_spec QuaternionAlgebra _ p) hr))
     R0 idpath true right_scalar_positive).
  exact (lt_irrefl 0 (leq_trans (_ : 1 <= 128)
    (leq_trans positive (leq_trans (segment_bounds _) negative)))).
Defined.

Print Assumptions outer_binary_rectangles_disjoint.
