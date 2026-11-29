(** The actual coarse-source parameter boxes lie inside the signed left
    cylinder domain.  The inner factor is the entire original output
    rectangle, and not a selected cell or vertex of that rectangle. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridBlocks
  Geometry.GridRegions Geometry.GridSphereCharts Geometry.ActiveGrid
  Geometry.PinnedRectangles Geometry.GridCharts Geometry.ActiveUnitInclusions
  Algebra.FiniteAlgebra Cochains.RegionCovers Cochains.BoxSections Carriers.ArithmeticCarrier.
From QuaternionicProjectiveStage2 Require Import AssociatorComparisonBoxes
  TripleGridChart TernaryReaderGeometry CylinderRegion CylinderGeometry
  CylinderRectangleCells AssociatorCylinderCells ScaledBoundary.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Definition parameter_box_parts (s : grid_cell 17)
  (bx by_ bz bu : grid_box 4) (bt : grid_box 1)
  (h : in_box 17 s (join_blocks 4 13 bx
    (join_blocks 4 9 by_ (join_blocks 4 5 bz (join_blocks 4 1 bu bt)))))
  : in_box 4 (cylinder_x s) bx * (in_box 4 (cylinder_y s) by_ *
     (in_box 4 (cylinder_z s) bz * (in_box 4 (cylinder_u s) bu * in_box 1 (cylinder_t s) bt))).
Proof.
  destruct (fst (join_blocks_membership 4 13 s _ _) h) as [x rest].
  destruct (fst (join_blocks_membership 4 9 _ _ _) rest) as [y rest'].
  destruct (fst (join_blocks_membership 4 5 _ _ _) rest') as [z rest''].
  exact (x,(y,(z,fst (join_blocks_membership 4 1 _ _ _) rest''))).
Defined.

Definition sixteenfold_padded_cell (old fine : grid_cell 4)
  (h : in_box 4 fine (comparison_scale_box 16 4 (cell_span 4 old)))
  : sixteenfold_cell_inclusion (quaternion_pad old) (refined_quaternion_pad fine).
Proof.
  destruct old as [o0 [o1 [o2 [o3 []]]]], fine as [f0 [f1 [f2 [f3 []]]]],
    h as [h0 [h1 [h2 [h3 []]]]].
  intros []; exact h0 || exact h1 || exact h2 || exact h3 ||
    exact (leq_refl 1024,leq_refl 1024).
Defined.

Section ParameterBoxes.
  Context `{Funext}.
  Definition left_inner_box (p : grid_cell 12) : grid_box 4 :=
    first_block 4 4 (pack8 (arithmetic_bounds QuaternionAlgebra
      (join_blocks 8 8 (ternary_first p) (ternary_middle p)))).

  Definition left_parameter_box (p : grid_cell 12) : grid_box 17 :=
    comparison_parameter_box 16 1024 p (left_inner_box p).

  Definition left_inner_box_valid p : valid_box 4 (left_inner_box p).
  Proof.
    pose (v := output_box_valid QuaternionAlgebra
      (join_blocks 8 8 (ternary_first p) (ternary_middle p))).
    exact (fst v,(fst (snd v),(fst (snd (snd v)),(fst (snd (snd (snd v))),tt)))).
  Defined.

  Definition left_parameter_box_valid p : valid_box 17 (left_parameter_box p)
    := comparison_parameter_box_valid 16 1024 p (left_inner_box p) (left_inner_box_valid p).

  Definition left_parameter_components p s
    (h : in_box 17 s (left_parameter_box p))
    : in_box 4 (cylinder_x s)
        (comparison_scale_box 16 4 (cell_span 4 (first_block 4 8 p))) *
      (in_box 4 (cylinder_y s)
        (comparison_scale_box 16 4 (cell_span 4 (first_block 4 4 (second_block 4 8 p)))) *
      (in_box 4 (cylinder_z s)
        (comparison_scale_box 16 4 (cell_span 4 (second_block 4 4 (second_block 4 8 p)))) *
      (in_box 4 (cylinder_u s) (comparison_scale_box 16 4 (left_inner_box p)) *
       in_box 1 (cylinder_t s) ((0,1024),tt)))).
  Proof.
    apply parameter_box_parts. exact h.
  Defined.

  Definition left_parameter_output p u
    (h : in_box 4 u (comparison_scale_box 16 4 (left_inner_box p)))
    : refined_output_rectangle (join_blocks 8 8 (ternary_first p) (ternary_middle p))
        (refined_quaternion_pad u).
  Proof.
    destruct u as [u0 [u1 [u2 [u3 []]]]], h as [h0 [h1 [h2 [h3 []]]]].
    intros []; exact h0 || exact h1 || exact h2 || exact h3 ||
      exact (leq_refl 1024,leq_refl 1024).
  Defined.

  Definition left_parameter_source_boundaries p
    (h : region_member ternary_reader_source p)
    : region_member (cube_boundary 4 127) (first_block 4 8 p) *
      (region_member (cube_boundary 4 127) (first_block 4 4 (second_block 4 8 p)) *
       region_member (cube_boundary 4 127) (second_block 4 4 (second_block 4 8 p))).
  Proof.
    destruct h as [[[cube x] y] z].
    destruct (fst (triple_grid_membership 4 4 4 p _ _ _) cube) as [bx [by_ bz]].
    split; [split; [exact bx|]|split; split; try exact by_; try exact bz].
    - apply (snd (pattern_wall_membership (@face 4) 127 4 (all_free_pattern 4)
        idmap (fun _ _ e => e) _)).
      exact (fst (pattern_wall_membership (@face 12) 127 4 (all_free_pattern 4)
        (first_block 4 8) (first_block_face 4 8) p) x).
    - apply (snd (pattern_wall_membership (@face 4) 127 4 (all_free_pattern 4)
        idmap (fun _ _ e => e) _)).
      exact (fst (pattern_wall_membership (@face 12) 127 4 (all_free_pattern 4)
        (fun s => first_block 4 4 (second_block 4 8 s)) (triple_middle_face 4 4 4) p) y).
    - apply (snd (pattern_wall_membership (@face 4) 127 4 (all_free_pattern 4)
        idmap (fun _ _ e => e) _)).
      exact (fst (pattern_wall_membership (@face 12) 127 4 (all_free_pattern 4)
        (fun s => second_block 4 4 (second_block 4 8 s)) (triple_right_face 4 4 4) p) z).
  Defined.

  Definition left_parameter_in_cylinder p
    (h : region_member ternary_reader_source p) s
    (inside : in_box 17 s (left_parameter_box p))
    : region_member (cylinder_safe_region left_cylinder_polynomial) s.
  Proof.
    pose (boundaries := left_parameter_source_boundaries p h).
    destruct (left_parameter_components p s inside) as [x [y [z [u t]]]].
    destruct h as [[[cube xwall] ywall] zwall].
    destruct (fst (triple_grid_membership 4 4 4 p _ _ _) cube) as [bx [by_ bz]].
    pose (hp := quaternion_pad_cube _ bx).
    pose (hq := quaternion_pad_cube _ by_).
    pose (hr := quaternion_pad_cube _ bz).
    pose (wp := quaternion_pad_wall (@face 12) (first_block 4 8)
      (first_block_face 4 8) p xwall).
    pose (wq := quaternion_pad_wall (@face 12)
      (fun s => first_block 4 4 (second_block 4 8 s)) (triple_middle_face 4 4 4) p ywall).
    pose (wr := quaternion_pad_wall (@face 12)
      (fun s => second_block 4 4 (second_block 4 8 s)) (triple_right_face 4 4 4) p zwall).
    pose (iu := left_parameter_output p (cylinder_u s) u).
    apply (left_cylinder_parameter_member (ternary_first p) (ternary_middle p) (ternary_last p)
      hp hq hr wp wq wr s (sixteenfold_padded_cell _ _ x)
      (sixteenfold_padded_cell _ _ y) (sixteenfold_padded_cell _ _ z) iu (snd (fst t))).
    exact (scaled_sphere3_boundary 16 127 2047 _ _ idpath (fst boundaries) x,
      (scaled_sphere3_boundary 16 127 2047 _ _ idpath (fst (snd boundaries)) y,
      (scaled_sphere3_boundary 16 127 2047 _ _ idpath (snd (snd boundaries)) z,
      (refined_output_boundary (ternary_first p) (ternary_middle p) hp hq wp wq
        (cylinder_u s) iu,t)))).
  Defined.

  Definition left_parameter_solid p
    (h : region_member ternary_reader_source p) (X : Type0)
    : IsEquiv (box_constant 17 (left_parameter_box p) X)
    := solid_box 17 (left_parameter_box p) (left_parameter_box_valid p)
      (fun s inside => lt_leq_lt_trans
        (cylinder_safe_dimension left_cylinder_polynomial s
          (left_parameter_in_cylinder p h s inside)) (_ : 13 < 17)) X.
End ParameterBoxes.

Print Assumptions left_parameter_in_cylinder.
Print Assumptions left_parameter_solid.
