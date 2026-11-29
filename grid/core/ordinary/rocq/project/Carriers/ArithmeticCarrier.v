(** The actual solid, monotone target rectangle for each source cell.
    Input signs are computed from the eight-coordinate product. Inactive
    coordinates stay at the midpoint and the second factor is the unit. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.Cells Geometry.GridCharts
  Cochains.SectionRestriction Cochains.RegionCovers Geometry.GridRegions Geometry.GridBlocks
  Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.ActiveGrid
  Geometry.ActiveUnitInclusions Geometry.ActiveUnitBoxes Geometry.ActiveSigns
  Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors Carriers.CarrierRestrictionData2.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope type_scope.

Definition pack8_eta {A : Type0} (p : grid_vector A 8) : pack8 (component8 p) = p.
Proof. destruct p as [a [b [c [d [e [f [g [h []]]]]]]]]. reflexivity. Defined.
Definition in_box8_to (p : grid_cell 8) (b : grid_box 8) (h : in_box 8 p b) :
  forall i, in_bounds (component8 p i) (component8 b i).
Proof.
  destruct p as [a0 [a1 [a2 [a3 [a4 [a5 [a6 [a7 []]]]]]]]].
  destruct b as [b0 [b1 [b2 [b3 [b4 [b5 [b6 [b7 []]]]]]]]].
  destruct h as [h0 [h1 [h2 [h3 [h4 [h5 [h6 [h7 t]]]]]]]].
  intros []; assumption.
Defined.
Definition in_box8_from (p : grid_cell 8) (b : grid_box 8)
  (h : forall i, in_bounds (component8 p i) (component8 b i)) : in_box 8 p b.
Proof.
  rewrite <- (pack8_eta p), <- (pack8_eta b).
  exact (h R0,(h R1,(h R2,(h R3,(h R4,(h R5,(h R6,(h R7,tt)))))))).
Defined.

Definition pattern_bound_at top n : forall modes k, k < n ->
  grid_lookup n (64,64) (pattern_box top n modes) k =
  pattern_bounds top (grid_lookup n (FixedAxis 64) modes k).
Proof.
  induction n as [|n IH]; intros modes k bound.
  - exact (Empty_rec (lt_irrefl 0 (leq_trans (leq_succ (leq_zero_l k)) bound))).
  - destruct k; [reflexivity|apply IH; exact (leq_pred' bound)].
Defined.
Definition axis_bound_at top (modes : GridAxisPattern 8) i :
  component8 (pattern_box top 8 modes) i =
  pattern_bounds top (grid_lookup 8 (FixedAxis 64) modes (axis_index i)).
Proof. rewrite (component_lookup (64,64) _ i). apply pattern_bound_at. destruct i; exact _. Defined.

Definition indexed_flank top n : forall (modes : GridAxisPattern n) p k, k < n ->
  grid_lookup n (FixedAxis 64) modes k = FreeAxis ->
  (segment_hi (grid_lookup n (0,false) p k) <= 0) + (S top <= segment_lo (grid_lookup n (0,false) p k)) ->
  pattern_flank top n modes p.
Proof.
  induction n as [|n IH]; intros modes p k bound selected witness.
  - exact (Empty_rec (lt_irrefl 0 (leq_trans (leq_succ (leq_zero_l k)) bound))).
  - destruct modes as [mode tail]. destruct k as [|k].
    + change (mode = FreeAxis) in selected. destruct selected^.
      destruct witness as [lo|hi]; [exact (inl (inr lo))|exact (inr hi)].
    + pose (step := IH tail (snd p) k (leq_pred' bound) selected witness).
      destruct mode; [exact (inl (inl step))|exact step].
Defined.

Local Notation l := (first_block 8 8).
Local Notation r := (second_block 8 8).
Local Notation mode := algebra_axis.
Section Rectangle.
  Context `{Funext} (a : HopfAlgebra).
  Local Notation d := (algebra_dimension a).
  Local Notation pat := (active_input_pattern d).
  Definition arithmetic_bounds (p : grid_cell 16) i : Bounds :=
    match mode a i with
    | FixedAxis k => (k,k)
    | FreeAxis =>
      if decide_cell_sign (l p) (r p) i true then (128,128) else
      if decide_cell_sign (l p) (r p) i false then (0,0) else (0,128)
    end.
  Definition bounds_description p i (z : Segment) :
    in_bounds z (arithmetic_bounds p i) <->
    (in_bounds z (pattern_bounds 127 (mode a i))) *
    ((mode a i = FreeAxis) -> forall b, cell_sign (l p) (r p) i b ->
      if b then 128 <= segment_lo z else segment_hi z <= 0).
  Proof.
    unfold arithmetic_bounds; destruct (mode a i) as [|k].
    - destruct (decide_cell_sign (l p) (r p) i true) as [pos|np].
      + split.
        * intros [lo hi]. split; [exact (leq_zero_l _,hi)|].
          intros _ [] sign; [exact lo|exact (Empty_rec (signs_exclusive _ _ _ pos sign))].
        * intros [[_ hi] h]. exact (h idpath true pos,hi).
      + destruct (decide_cell_sign (l p) (r p) i false) as [neg|nn].
        * split.
          -- intros [lo hi]. split; [exact (lo,leq_trans hi (leq_zero_l _))|].
             intros _ [] sign; [exact (Empty_rec (np sign))|exact hi].
          -- intros [[lo _] h]. exact (lo,h idpath false neg).
        * split.
          -- intro h; split; [exact h|].
             intros _ [] sign; [exact (Empty_rec (np sign))|exact (Empty_rec (nn sign))].
          -- exact fst.
    - split; [intro h; split; [exact h|intros e; discriminate e]|exact fst].
  Defined.

  Definition output_box p := join_blocks 8 8 (pack8 (arithmetic_bounds p))
    (pattern_box 127 8 active_unit_pattern).
  Definition output_region p := grid_box_region 16 (output_box p).

  Definition output_box_valid p : valid_box 16 (output_box p).
  Proof.
    refine (join_blocks_valid 8 8 (pack8 (arithmetic_bounds p))
      (pattern_box 127 8 active_unit_pattern) _ (pattern_box_valid 127 8 active_unit_pattern)).
    assert (h : forall i, fst (arithmetic_bounds p i) <= snd (arithmetic_bounds p i)).
    { intro i. unfold arithmetic_bounds; destruct (mode a i);
        repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact _. }
    exact (h R0,(h R1,(h R2,(h R3,(h R4,(h R5,(h R6,(h R7,tt)))))))).
  Defined.
  Definition output_solid X p := grid_box_solid 16 (_ : 16 < 17) X
    (output_box p) (output_box_valid p).

  Definition output_spec p q : region_member (output_region p) q <->
    in_box 8 (l q) (pattern_box 127 8 pat) *
    (in_box 8 (r q) (pattern_box 127 8 active_unit_pattern) *
     (forall i, mode a i = FreeAxis -> forall b, cell_sign (l p) (r p) i b -> mesh_facet (l q) i b)).
  Proof.
    split.
    - intro h. destruct (fst (join_blocks_membership 8 8 q _ _) h) as [bx u].
      assert (parts : forall i, in_bounds (component8 (l q) i) (arithmetic_bounds p i)).
      { intro i. rewrite <- (component_pack8 (arithmetic_bounds p) i). exact (in_box8_to _ _ bx i). }
      split.
      + apply in_box8_from; intro i. rewrite axis_bound_at. exact (fst (fst (bounds_description p i _) (parts i))).
      + split; [exact u|]. intro i. exact (snd (fst (bounds_description p i _) (parts i))).
    - intros [bx [u signs]]. apply (snd (join_blocks_membership 8 8 q _ _)); split; [|exact u].
      apply in_box8_from; intro i. rewrite component_pack8. apply (snd (bounds_description p i _)).
      split; [|exact (signs i)]. rewrite <- (axis_bound_at 127 pat i). exact (in_box8_to _ _ bx i).
  Defined.
  Definition output_monotone q p (h : face q p) : region_inclusion (output_region q) (output_region p).
  Proof.
    intros z v. destruct (fst (output_spec q z) v) as [bx [u signs]].
    apply (snd (output_spec p z)); split; [exact bx|]. split; [exact u|].
    intros i on b s. apply (signs i on b).
    exact (sign_subface _ _ _ _ i b (first_block_face 8 8 _ _ h) (second_block_face 8 8 _ _ h) s).
  Defined.
  Definition output_image : CarrierImage (@face 16) output_region
    (region_member (active_product_region d)) (active_target_region d).
  Proof.
    intros p v q h. destruct (fst (output_spec p q) h) as [bx [u signs]].
    split.
    - change (in_box 16 q (pattern_box 127 16 (join_blocks 8 8 pat active_unit_pattern))).
      rewrite (joined_pattern_box 127 8 8 pat active_unit_pattern).
      exact (snd (join_blocks_membership 8 8 q _ _) (bx,u)).
    - apply (snd (pattern_wall_membership (@face 16) 127 16 (active_target_pattern d)
          idmap (fun _ _ h => h) q)). apply (inject_first_flank 127 8 8 pat active_unit_pattern q).
      destruct (algebra_signed_cell a p v) as [i [b [on sigb]]].
      assert (bound : axis_index i < 8) by (destruct i; exact _).
      refine (indexed_flank 127 8 pat (l q) (axis_index i) bound on _).
      pose proof (signs i on b sigb) as facet. unfold mesh_facet in facet.
      rewrite (component_lookup (0,false) _ i) in facet.
      destruct b; [exact (inr facet)|exact (inl facet)].
  Defined.
End Rectangle.

