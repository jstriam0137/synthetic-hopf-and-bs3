(** A solid, monotone target rectangle for the direct quaternionic
    ternary polynomial on the original radius-64 grid.

    This is local carrier geometry.  TripleGridChart and TernaryReader
    now supply the source chart and direct ternary map; comparison with
    the two composed binary readers remains open. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts
  Cochains.SectionRestriction Cochains.RegionCovers Geometry.GridRegions
  Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.ActiveGrid Geometry.ActiveSigns Geometry.ActiveUnitInclusions Geometry.ActiveUnitBoxes
  Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors
  Carriers.ArithmeticCarrier Carriers.CarrierRestrictionData2.
Require Import QuaternionicAssociativity.FiniteQuaternionCoordinates.
Require Import QuaternionicProjectiveStage2.AssociatorTernaryGrid.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope type_scope.

Local Notation R := integer_ring.
Local Notation op := (oct_product R).
Local Notation left := (first_block 8 8).
Local Notation right := (second_block 8 8).
Local Notation mode := (algebra_axis QuaternionAlgebra).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Definition quaternion_ternary_sign :=
  ternary_cell_sign (fun x y z => op (op x y) z).

Definition ternary_sign_subface p q r p' q' r' i b
  (fp : face p' p) (fq : face q' q) (fr : face r' r)
  (sign : quaternion_ternary_sign p q r i b) :
  quaternion_ternary_sign p' q' r' i b :=
  fun v w u hv hw hu => sign v w u
    (face_vertex p' p fp v hv) (face_vertex q' q fq w hw) (face_vertex r' r fr u hu).

Definition ternary_signs_exclusive p q r i
  (positive : quaternion_ternary_sign p q r i true)
  (negative : quaternion_ternary_sign p q r i false) : Empty.
Proof.
  pose (a := positive _ _ _ (lower_is_vertex p) (lower_is_vertex q) (lower_is_vertex r)).
  pose (b := negative _ _ _ (lower_is_vertex p) (lower_is_vertex q) (lower_is_vertex r)).
  clearbody a b.
  destruct (coord (op (op (vertex_oct (lower_corner p)) (vertex_oct (lower_corner q)))
    (vertex_oct (lower_corner r))) i); exact a || exact b.
Defined.

Local Fixpoint ternary_decide_corners (n : nat) :
  forall (P : grid_vector Bool n -> Type), (forall f, Decidable (P f)) ->
    Decidable (forall f, P f).
Proof.
  destruct n as [|n]; intros P d.
  - destruct (d tt) as [yes|no].
    + left. intros []; exact yes.
    + right. intro h. exact (no (h tt)).
  - destruct (ternary_decide_corners n (fun f => P (true,f)) (fun f => d (true,f)))
      as [yes|no].
    2: { right. intro h. exact (no (fun f => h (true,f))). }
    destruct (ternary_decide_corners n (fun f => P (false,f)) (fun f => d (false,f)))
      as [yes'|no].
    + left. intros [[] f]; [exact (yes f)|exact (yes' f)].
    + right. intro h. exact (no (fun f => h (false,f))).
Defined.

Local Definition ternary_decide_sign b x : Decidable (has_sign b x).
Proof. destruct b,x; cbn; exact _. Defined.

Definition decide_quaternion_ternary_sign `{Funext} p q r i b :
  Decidable (quaternion_ternary_sign p q r i b).
Proof.
  pose (test := fun a c d => has_sign b (coord
    (op (op (vertex_oct (corner p a)) (vertex_oct (corner q c)))
      (vertex_oct (corner r d))) i)).
  destruct (ternary_decide_corners 8 (fun a => forall c d, test a c d)
    (fun a => ternary_decide_corners 8 (fun c => forall d, test a c d)
      (fun c => ternary_decide_corners 8 (test a c) (fun d => ternary_decide_sign _ _))))
    as [yes|no].
  - left. intros v w u hv hw hu.
    destruct (vertex_is_corner p v hv) as [a pa].
    destruct (vertex_is_corner q w hw) as [c pc].
    destruct (vertex_is_corner r u hu) as [d pd].
    rewrite <- pa, <- pc, <- pd. exact (yes a c d).
  - right. intro good. apply no. intros a c d.
    exact (good _ _ _ (corner_is_vertex p a) (corner_is_vertex q c) (corner_is_vertex r d)).
Defined.

Section TernaryRectangle.
  Context `{Funext}.

  Definition ternary_arithmetic_bounds (p q r : grid_cell 8) i : Bounds :=
    match mode i with
    | FixedAxis k => (k,k)
    | FreeAxis =>
      if decide_quaternion_ternary_sign p q r i true then (128,128) else
      if decide_quaternion_ternary_sign p q r i false then (0,0) else (0,128)
    end.

  Definition ternary_bounds_description p q r i (z : Segment) :
    in_bounds z (ternary_arithmetic_bounds p q r i) <->
    in_bounds z (pattern_bounds 127 (mode i)) *
    ((mode i = FreeAxis) -> forall b, quaternion_ternary_sign p q r i b ->
      if b then 128 <= segment_lo z else segment_hi z <= 0).
  Proof.
    unfold ternary_arithmetic_bounds. destruct (mode i) as [|k].
    - destruct (decide_quaternion_ternary_sign p q r i true) as [pos|np].
      + split.
        * intros [lo hi]. split; [exact (leq_zero_l _,hi)|].
          intros _ [] sign; [exact lo|exact (Empty_rec (ternary_signs_exclusive _ _ _ _ pos sign))].
        * intros [[_ hi] h]. exact (h idpath true pos,hi).
      + destruct (decide_quaternion_ternary_sign p q r i false) as [neg|nn].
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

  Definition ternary_output_box p q r :=
    join_blocks 8 8 (pack8 (ternary_arithmetic_bounds p q r))
      (pattern_box 127 8 active_unit_pattern).
  Definition ternary_output_region p q r := grid_box_region 16 (ternary_output_box p q r).

  Definition ternary_output_box_valid p q r : valid_box 16 (ternary_output_box p q r).
  Proof.
    refine (join_blocks_valid 8 8 (pack8 (ternary_arithmetic_bounds p q r))
      (pattern_box 127 8 active_unit_pattern) _ (pattern_box_valid 127 8 active_unit_pattern)).
    assert (h : forall i, fst (ternary_arithmetic_bounds p q r i) <=
      snd (ternary_arithmetic_bounds p q r i)).
    { intro i. unfold ternary_arithmetic_bounds. destruct (mode i);
        repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact _. }
    exact (h R0,(h R1,(h R2,(h R3,(h R4,(h R5,(h R6,(h R7,tt)))))))).
  Defined.

  Definition ternary_output_solid X p q r :=
    grid_box_solid 16 (_ : 16 < 17) X
      (ternary_output_box p q r) (ternary_output_box_valid p q r).

  Definition ternary_output_spec p q r z :
    region_member (ternary_output_region p q r) z <->
    in_box 8 (left z) quaternion_box *
    (in_box 8 (right z) (pattern_box 127 8 active_unit_pattern) *
     (forall i, mode i = FreeAxis -> forall b, quaternion_ternary_sign p q r i b ->
       mesh_facet (left z) i b)).
  Proof.
    split.
    - intro h. destruct (fst (join_blocks_membership 8 8 z _ _) h) as [bx unit].
      assert (parts : forall i,
        in_bounds (component8 (left z) i) (ternary_arithmetic_bounds p q r i)).
      { intro i. rewrite <- (component_pack8 (ternary_arithmetic_bounds p q r) i).
        exact (in_box8_to _ _ bx i). }
      split.
      + apply in_box8_from. intro i. rewrite axis_bound_at.
        exact (fst (fst (ternary_bounds_description p q r i _) (parts i))).
      + split; [exact unit|]. intro i.
        exact (snd (fst (ternary_bounds_description p q r i _) (parts i))).
    - intros [bx [unit signs]]. apply (snd (join_blocks_membership 8 8 z _ _)).
      split; [|exact unit]. apply in_box8_from. intro i.
      rewrite component_pack8. apply (snd (ternary_bounds_description p q r i _)).
      split; [|exact (signs i)].
      rewrite <- (axis_bound_at 127 (active_input_pattern 3) i).
      exact (in_box8_to _ _ bx i).
  Defined.

  Definition ternary_output_monotone p q r p' q' r'
    (fp : face p' p) (fq : face q' q) (fr : face r' r) :
    region_inclusion (ternary_output_region p' q' r') (ternary_output_region p q r).
  Proof.
    intros z h. destruct (fst (ternary_output_spec p' q' r' z) h) as [bx [unit signs]].
    apply (snd (ternary_output_spec p q r z)). split; [exact bx|].
    split; [exact unit|]. intros i free b sign. apply (signs i free b).
    exact (ternary_sign_subface p q r p' q' r' i b fp fq fr sign).
  Defined.

  Definition ternary_output_image p q r
    (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
    (hr : in_box 8 r quaternion_box)
    (wp : pattern_flank 127 8 (active_input_pattern 3) p)
    (wq : pattern_flank 127 8 (active_input_pattern 3) q)
    (wr : pattern_flank 127 8 (active_input_pattern 3) r) :
    region_inclusion (ternary_output_region p q r) (active_target_region 3).
  Proof.
    intros z h. destruct (fst (ternary_output_spec p q r z) h) as [bx [unit signs]].
    split.
    - change (in_box 16 z (pattern_box 127 16
        (join_blocks 8 8 (active_input_pattern 3) active_unit_pattern))).
      rewrite (joined_pattern_box 127 8 8 (active_input_pattern 3) active_unit_pattern).
      exact (snd (join_blocks_membership 8 8 z _ _) (bx,unit)).
    - apply (snd (pattern_wall_membership (@face 16) 127 16 (active_target_pattern 3)
        idmap (fun _ _ h => h) z)).
      apply (inject_first_flank 127 8 8 (active_input_pattern 3) active_unit_pattern z).
      destruct (quaternion_ternary_grid_chart p q r hp hq hr wp wq wr)
        as [i [b [free [sign other]]]].
      assert (bound : axis_index i < 8) by (destruct i; exact _).
      refine (indexed_flank 127 8 (active_input_pattern 3) (left z) (axis_index i) bound free _).
      pose proof (signs i free b sign) as facet. unfold mesh_facet in facet.
      rewrite (component_lookup (0,false) _ i) in facet.
      destruct b; [exact (inr facet)|exact (inl facet)].
  Defined.
End TernaryRectangle.

Print Assumptions ternary_output_solid.
Print Assumptions ternary_output_monotone.
Print Assumptions ternary_output_image.
