(** A direct, untruncated ternary quaternionic sphere map, built from
    the checked ternary arithmetic carrier and a genuine triple source
    chart.  This module supplies the padding and carrier geometry. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridBlocks
  Geometry.GridRegions Geometry.GridRectangles Geometry.WallUnions
  Geometry.PinnedRectangles Geometry.ActiveGrid Geometry.ActiveUnitInclusions
  Geometry.SmallActiveCharts Cochains.RegionCovers Cochains.GradedSections
  Carriers.OctonionCarrierCore Carriers.CollageBase
  Carriers.CarrierRestrictionData2.
From QuaternionicProjectiveStage2 Require Import TripleGridChart AssociatorTernaryCarrier.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Fixpoint midpoint_cells (n : nat) : grid_cell n :=
  match n with 0 => tt | S k => ((64,false),midpoint_cells k) end.

Definition append_fixed_faces (n m : nat) :
  forall (p q : grid_cell n) (u : grid_cell m), face p q ->
    face (join_blocks n m p u) (join_blocks n m q u).
Proof.
  induction n as [|n IH]; intros p q u h.
  - exact (face_reflexive m u).
  - destruct p as [p ps], q as [q qs], h as [h hs].
    exact (h, IH ps qs u hs).
Defined.

Definition quaternion_pad (p : grid_cell 4) : grid_cell 8
  := join_blocks 4 4 p (midpoint_cells 4).

Definition quaternion_pad_face p q (h : face p q)
  : face (quaternion_pad p) (quaternion_pad q)
  := append_fixed_faces 4 4 p q (midpoint_cells 4) h.

Definition quaternion_pad_cube (p : grid_cell 4)
  (h : in_box 4 p (cube_box 127 4))
  : in_box 8 (quaternion_pad p) (pattern_box 127 8 (active_input_pattern 3)).
Proof.
  destruct p as [a [b [c [d []]]]].
  destruct h as [ha [hb [hc [hd []]]]].
  exact (ha,(hb,(hc,(hd,
    ((leq_refl 64,leq_refl 64),
     ((leq_refl 64,leq_refl 64),
      ((leq_refl 64,leq_refl 64),
       ((leq_refl 64,leq_refl 64),tt)))))))).
Defined.

Definition quaternion_pad_wall {C : Type0} (F : C -> C -> Type0)
  (a : C -> grid_cell 4) (fa : respects F 4 a) (p : C)
  (h : region_member (wall_support F (coordinate_walls F 127 4 a fa)) p)
  : pattern_flank 127 8 (active_input_pattern 3) (quaternion_pad (a p)).
Proof.
  apply (fst (pattern_wall_membership F 127 8 (active_input_pattern 3)
    (fun x => quaternion_pad (a x))
    (fun x y e => quaternion_pad_face _ _ (fa x y e)) p)).
  exact h.
Defined.

Definition ternary_first (p : grid_cell 12) :=
  quaternion_pad (first_block 4 8 p).
Definition ternary_middle (p : grid_cell 12) :=
  quaternion_pad (first_block 4 4 (second_block 4 8 p)).
Definition ternary_last (p : grid_cell 12) :=
  quaternion_pad (second_block 4 4 (second_block 4 8 p)).

Definition ternary_reader_source := triple_boundary_region 4 4 4 127.

Section TernaryReader.
  Context `{Funext}.

  Definition ternary_reader_region (p : grid_cell 12) :=
    ternary_output_region (ternary_first p) (ternary_middle p) (ternary_last p).

  Definition ternary_reader_geometry : CollageGeometry (grid_cell 12) (grid_cell 16) :=
    {| coll_pr := @proper_face 12; coll_le := @face 12;
       coll_weak := grid_weaken 12; coll_rank := cell_dim 12;
       coll_tf := @proper_face 16; coll_tl := @face 16;
       coll_tw := grid_weaken 16; coll_dim := cell_dim 16;
       coll_target := ternary_reader_region |}.

  Definition ternary_reader_inside (q p : grid_cell 12) (h : proper_face q p)
    : region_inclusion (ternary_reader_region q) (ternary_reader_region p).
  Proof.
    apply ternary_output_monotone.
    - exact (quaternion_pad_face _ _ (first_block_face 4 8 _ _ (fst h))).
    - exact (quaternion_pad_face _ _ (triple_middle_face 4 4 4 _ _ (fst h))).
    - exact (quaternion_pad_face _ _ (triple_right_face 4 4 4 _ _ (fst h))).
  Defined.

  Definition ternary_reader_image : CarrierImage (@face 16) ternary_reader_region
    (region_member ternary_reader_source) (active_target_region 3).
  Proof.
    intros p h.
    destruct h as [[[cube leftwall] middlewall] rightwall].
    destruct (fst (triple_grid_membership 4 4 4 p
      (cube_box 127 4) (cube_box 127 4) (cube_box 127 4)) cube)
      as [a [b c]].
    refine (ternary_output_image (ternary_first p) (ternary_middle p) (ternary_last p)
      (quaternion_pad_cube _ a) (quaternion_pad_cube _ b) (quaternion_pad_cube _ c)
      _ _ _).
    - exact (quaternion_pad_wall (@face 12) (first_block 4 8)
        (first_block_face 4 8) p leftwall).
    - exact (quaternion_pad_wall (@face 12)
        (fun s => first_block 4 4 (second_block 4 8 s))
        (triple_middle_face 4 4 4) p middlewall).
    - exact (quaternion_pad_wall (@face 12)
        (fun s => second_block 4 4 (second_block 4 8 s))
        (triple_right_face 4 4 4) p rightwall).
  Defined.

End TernaryReader.

Print Assumptions ternary_reader_image.
