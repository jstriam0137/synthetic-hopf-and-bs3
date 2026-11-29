(** A solid target rectangle specified by a decidable system of forced facets.
    Only the facet predicates and their incompatibility are inputs. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.Cells Geometry.GridCharts Geometry.GridBlocks
  Cochains.RegionCovers Geometry.GridRegions Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.ActiveGrid Geometry.ActiveSigns Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors
  Carriers.ArithmeticCarrier.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope type_scope.

Definition segment_facet (z : Segment) (b : Bool) : Type0 :=
  if b then 128 <= segment_lo z else segment_hi z <= 0.
Definition segment_facet_down q p (h : segment_face q p) (b : Bool) :
  segment_facet p b -> segment_facet q b.
Proof.
  destruct b; intro f; [exact (leq_trans f (fst h))|exact (leq_trans (snd h) f)].
Defined.
Definition segment_facet_exclusive p : segment_facet p true -> segment_facet p false -> Empty.
Proof.
  intros hi lo. apply (lt_irrefl 0).
  exact (leq_trans (_ : 1 <= 128) (leq_trans hi (leq_trans (segment_bounds p) lo))).
Defined.

Section Rectangle.
  Context (a : HopfAlgebra) (req : Axis -> Bool -> Type0)
    (test : forall i b, Decidable (req i b))
    (exclusive : forall i, req i true -> req i false -> Empty).
  Local Notation pat := (active_input_pattern (algebra_dimension a)).
  Definition forced_bounds i : Bounds :=
    match algebra_axis a i with
    | FixedAxis k => (k,k)
    | FreeAxis => if test i true then (128,128) else if test i false then (0,0) else (0,128)
    end.
  Definition forced_description i z : in_bounds z (forced_bounds i) <->
    in_bounds z (pattern_bounds 127 (algebra_axis a i)) *
      (algebra_axis a i = FreeAxis -> forall b, req i b -> segment_facet z b).
  Proof.
    unfold forced_bounds; destruct (algebra_axis a i) as [|k].
    - destruct (test i true) as [pos|np].
      + split.
        * intros [lo hi]. split; [exact (leq_zero_l _,hi)|].
          intros _ [] s; [exact lo|exact (Empty_rec (exclusive i pos s))].
        * intros [[_ hi] s]. exact (s idpath true pos,hi).
      + destruct (test i false) as [neg|nn].
        * split.
          -- intros [lo hi]. split; [exact (lo,leq_trans hi (leq_zero_l _))|].
             intros _ [] s; [exact (Empty_rec (np s))|exact hi].
          -- intros [[lo _] s]. exact (lo,s idpath false neg).
        * split.
          -- intro h; split; [exact h|]. intros _ [] s; [exact (Empty_rec (np s))|exact (Empty_rec (nn s))].
          -- exact fst.
    - split; [intro h; split; [exact h|intros e; discriminate e]|exact fst].
  Defined.

  Definition forced_box := join_blocks 8 8 (pack8 forced_bounds) (pattern_box 127 8 active_unit_pattern).
  Definition forced_region := grid_box_region 16 forced_box.
  Definition forced_valid : valid_box 16 forced_box.
  Proof.
    refine (join_blocks_valid 8 8 (pack8 forced_bounds) (pattern_box 127 8 active_unit_pattern)
      _ (pattern_box_valid 127 8 active_unit_pattern)).
    assert (h : forall i, fst (forced_bounds i) <= snd (forced_bounds i)).
    { intro i; unfold forced_bounds. destruct (algebra_axis a i), (test i true), (test i false); exact _. }
    exact (h R0,(h R1,(h R2,(h R3,(h R4,(h R5,(h R6,(h R7,tt)))))))).
  Defined.
  Definition forced_solid `{Funext} X := grid_box_solid 16 (_ : 16 < 17) X forced_box forced_valid.

  Definition forced_spec q : region_member forced_region q <->
    in_box 8 (first_block 8 8 q) (pattern_box 127 8 pat) *
    (in_box 8 (second_block 8 8 q) (pattern_box 127 8 active_unit_pattern) *
    (forall i, algebra_axis a i = FreeAxis -> forall b, req i b -> mesh_facet (first_block 8 8 q) i b)).
  Proof.
    split.
    - intro h. destruct (fst (join_blocks_membership 8 8 q _ _) h) as [bx u].
      assert (part : forall i, in_bounds (component8 (first_block 8 8 q) i) (forced_bounds i)).
      { intro i. rewrite <- (component_pack8 forced_bounds i). exact (in_box8_to _ _ bx i). }
      split.
      + apply in_box8_from; intro i. rewrite axis_bound_at. exact (fst (fst (forced_description i _) (part i))).
      + split; [exact u|]. intro i. exact (snd (fst (forced_description i _) (part i))).
    - intros [bx [u facets]]. apply (snd (join_blocks_membership 8 8 q _ _)); split; [|exact u].
      apply in_box8_from; intro i. rewrite component_pack8. apply (snd (forced_description i _)).
      split; [|exact (facets i)]. rewrite <- (axis_bound_at 127 pat i). exact (in_box8_to _ _ bx i).
  Defined.
End Rectangle.
