(** An actual signed carrier for any quaternion-valued map on grid
    vertices.  Its domain is the ordinary decidable region where a
    coordinate has a uniform strict sign.  This generic construction
    will be used for both interpolation cylinders. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.GridRegions
  Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.ActiveGrid Geometry.ActiveSigns Geometry.ActiveUnitInclusions
  Geometry.ActiveUnitBoxes Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors
  Cochains.Incidence Cochains.RegionCovers Carriers.CarrierRestrictionData2
  Carriers.ArithmeticCarrier.
Require Import QuaternionicAssociativity.FiniteQuaternionCoordinates.
From QuaternionicProjectiveStage2 Require Import GridVertices AssociatorTernaryGrid
  AssociatorDirectionalBounds.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation mode := (algebra_axis QuaternionAlgebra).
Local Notation left := (first_block 8 8).
Local Notation right := (second_block 8 8).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Section Polynomial.
  Context `{Funext} (n : nat) (polynomial : grid_vector nat n -> H4).

  Definition polynomial_cell_sign (p : grid_cell n) (i : Axis) (b : Bool)
    := forall v, grid_vertex n p v ->
        has_sign b (coord (quaternion_embedding (polynomial v)) i).

  Definition polynomial_sign_subface p q i b (f : face p q)
    (h : polynomial_cell_sign q i b) : polynomial_cell_sign p i b
    := fun v hv => h v (grid_face_vertex n p q f v hv).

  Definition polynomial_signs_exclusive p i
    (positive : polynomial_cell_sign p i true)
    (negative : polynomial_cell_sign p i false) : Empty.
  Proof.
    pose (a := positive _ (grid_lower_is_vertex n p)).
    pose (b := negative _ (grid_lower_is_vertex n p)).
    clearbody a b.
    destruct (coord (quaternion_embedding (polynomial (grid_lower n p))) i);
      exact a || exact b.
  Defined.

  Definition decide_polynomial_sign p i b : Decidable (polynomial_cell_sign p i b).
  Proof.
    apply grid_decide_vertices. intro v.
    destruct b, (coord (quaternion_embedding (polynomial v)) i); exact _.
  Defined.

  Definition PolynomialSignedChart p :=
    {i : QuaternionAxis & {b : Bool &
      polynomial_cell_sign p (quaternion_grid_axis i) b}}.

  Definition decide_polynomial_axis p i :
    Decidable {b : Bool & polynomial_cell_sign p (quaternion_grid_axis i) b}.
  Proof.
    destruct (decide_polynomial_sign p (quaternion_grid_axis i) true) as [yes|no].
    - left. exact (true;yes).
    - destruct (decide_polynomial_sign p (quaternion_grid_axis i) false) as [yes|no'].
      + left. exact (false;yes).
      + right. intros [[] h]; [exact (no h)|exact (no' h)].
  Defined.

  Definition decide_polynomial_chart p : Decidable (PolynomialSignedChart p).
  Proof.
    destruct (decide_polynomial_axis p Q0) as [yes|n0].
    { left. exact (Q0;yes). }
    destruct (decide_polynomial_axis p Q1) as [yes|n1].
    { left. exact (Q1;yes). }
    destruct (decide_polynomial_axis p Q2) as [yes|n2].
    { left. exact (Q2;yes). }
    destruct (decide_polynomial_axis p Q3) as [yes|n3].
    { left. exact (Q3;yes). }
    right. intros [[] h]; exact (n0 h) || exact (n1 h) || exact (n2 h) || exact (n3 h).
  Defined.

  Definition polynomial_safe_region : DecidableRegion (@face n).
  Proof.
    refine (@Build_DecidableRegion (grid_cell n) (@face n)
      (fun p => incidence_verdict (decide_polynomial_chart p)) _ _ _).
    - intro p. apply incidence_verdict_hprop.
    - intro p. destruct (decide_polynomial_chart p); exact _.
    - intros p q f h. apply incidence_mark.
      destruct (incidence_read (decide_polynomial_chart q) h) as [i [b sign]].
      exact (i;b;polynomial_sign_subface p q _ b f sign).
  Defined.

  Definition polynomial_arithmetic_bounds (p : grid_cell n) i : Bounds :=
    match mode i with
    | FixedAxis k => (k,k)
    | FreeAxis =>
      if decide_polynomial_sign p i true then (128,128) else
      if decide_polynomial_sign p i false then (0,0) else (0,128)
    end.

  Definition polynomial_bounds_description p i (z : Segment) :
    in_bounds z (polynomial_arithmetic_bounds p i) <->
    in_bounds z (pattern_bounds 127 (mode i)) *
    ((mode i = FreeAxis) -> forall b, polynomial_cell_sign p i b ->
      if b then 128 <= segment_lo z else segment_hi z <= 0).
  Proof.
    unfold polynomial_arithmetic_bounds. destruct (mode i) as [|k].
    - destruct (decide_polynomial_sign p i true) as [pos|np].
      + split.
        * intros [lo hi]. split; [exact (leq_zero_l _,hi)|].
          intros _ [] sign; [exact lo|exact (Empty_rec (polynomial_signs_exclusive _ _ pos sign))].
        * intros [[_ hi] h]. exact (h idpath true pos,hi).
      + destruct (decide_polynomial_sign p i false) as [neg|nn].
        * split.
          -- intros [lo hi]. split; [exact (lo,leq_trans hi (leq_zero_l _))|].
             intros _ [] sign; [exact (Empty_rec (np sign))|exact hi].
          -- intros [[lo _] h]. exact (lo,h idpath false neg).
        * split.
          -- intro h. split; [exact h|].
             intros _ [] sign; [exact (Empty_rec (np sign))|exact (Empty_rec (nn sign))].
          -- exact fst.
    - split; [intro h; split; [exact h|intros e; discriminate e]|exact fst].
  Defined.

  Definition polynomial_output_box p :=
    join_blocks 8 8 (pack8 (polynomial_arithmetic_bounds p))
      (pattern_box 127 8 active_unit_pattern).
  Definition polynomial_output_region p := grid_box_region 16 (polynomial_output_box p).

  Definition polynomial_output_box_valid p : valid_box 16 (polynomial_output_box p).
  Proof.
    refine (join_blocks_valid 8 8 (pack8 (polynomial_arithmetic_bounds p))
      (pattern_box 127 8 active_unit_pattern) _ (pattern_box_valid 127 8 active_unit_pattern)).
    assert (h : forall i, fst (polynomial_arithmetic_bounds p i) <=
      snd (polynomial_arithmetic_bounds p i)).
    { intro i. unfold polynomial_arithmetic_bounds. destruct (mode i);
        repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact _. }
    exact (h R0,(h R1,(h R2,(h R3,(h R4,(h R5,(h R6,(h R7,tt)))))))).
  Defined.

  Definition polynomial_output_solid X p :=
    grid_box_solid 16 (_ : 16 < 17) X
      (polynomial_output_box p) (polynomial_output_box_valid p).

  Definition polynomial_output_spec p z :
    region_member (polynomial_output_region p) z <->
    in_box 8 (left z) quaternion_box *
    (in_box 8 (right z) (pattern_box 127 8 active_unit_pattern) *
     (forall i, mode i = FreeAxis -> forall b, polynomial_cell_sign p i b ->
       mesh_facet (left z) i b)).
  Proof.
    split.
    - intro h. destruct (fst (join_blocks_membership 8 8 z _ _) h) as [bx unit].
      assert (parts : forall i,
        in_bounds (component8 (left z) i) (polynomial_arithmetic_bounds p i)).
      { intro i. rewrite <- (component_pack8 (polynomial_arithmetic_bounds p) i).
        exact (in_box8_to _ _ bx i). }
      split.
      + apply in_box8_from. intro i. rewrite axis_bound_at.
        exact (fst (fst (polynomial_bounds_description p i _) (parts i))).
      + split; [exact unit|]. intro i.
        exact (snd (fst (polynomial_bounds_description p i _) (parts i))).
    - intros [bx [unit signs]]. apply (snd (join_blocks_membership 8 8 z _ _)).
      split; [|exact unit]. apply in_box8_from. intro i.
      rewrite component_pack8. apply (snd (polynomial_bounds_description p i _)).
      split; [|exact (signs i)].
      rewrite <- (axis_bound_at 127 (active_input_pattern 3) i).
      exact (in_box8_to _ _ bx i).
  Defined.

  Definition polynomial_output_monotone p q (f : face p q) :
    region_inclusion (polynomial_output_region p) (polynomial_output_region q).
  Proof.
    intros z h. destruct (fst (polynomial_output_spec p z) h) as [bx [unit signs]].
    apply (snd (polynomial_output_spec q z)). split; [exact bx|].
    split; [exact unit|]. intros i free b sign. apply (signs i free b).
    exact (polynomial_sign_subface p q i b f sign).
  Defined.

  Definition polynomial_output_image p (safe : region_member polynomial_safe_region p)
    : region_inclusion (polynomial_output_region p) (active_target_region 3).
  Proof.
    intros z h. destruct (fst (polynomial_output_spec p z) h) as [bx [unit signs]].
    split.
    - change (in_box 16 z (pattern_box 127 16
        (join_blocks 8 8 (active_input_pattern 3) active_unit_pattern))).
      rewrite (joined_pattern_box 127 8 8 (active_input_pattern 3) active_unit_pattern).
      exact (snd (join_blocks_membership 8 8 z _ _) (bx,unit)).
    - apply (snd (pattern_wall_membership (@face 16) 127 16 (active_target_pattern 3)
        idmap (fun _ _ h => h) z)).
      apply (inject_first_flank 127 8 8 (active_input_pattern 3) active_unit_pattern z).
      destruct (incidence_read (decide_polynomial_chart p) safe) as [i [b sign]].
      assert (free : mode (quaternion_grid_axis i) = FreeAxis) by (destruct i; reflexivity).
      assert (bound : axis_index (quaternion_grid_axis i) < 8) by (destruct i; exact _).
      refine (indexed_flank 127 8 (active_input_pattern 3) (left z)
        (axis_index (quaternion_grid_axis i)) bound free _).
      pose proof (signs _ free b sign) as facet. unfold mesh_facet in facet.
      rewrite (component_lookup (0,false) _ _) in facet.
      destruct b; [exact (inr facet)|exact (inl facet)].
  Defined.
End Polynomial.

Print Assumptions polynomial_safe_region.
Print Assumptions polynomial_output_solid.
Print Assumptions polynomial_output_monotone.
Print Assumptions polynomial_output_image.
