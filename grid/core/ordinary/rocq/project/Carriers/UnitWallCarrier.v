(** The unit comparison carrier retains exactly the supporting facets of
    the moving factor on the chosen axis. It is a solid rectangle at every
    input, also at cells away from the unit slice. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.Cells Geometry.GridCharts Cochains.RegionCovers
  Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.ActiveGrid
  Geometry.ActiveUnitInclusions Geometry.ActiveUnitBoxes Geometry.ActiveSigns Algebra.FiniteAlgebra
  Algebra.AlgebraUnitSectors Carriers.ArithmeticCarrier Geometry.FacetRectangle Carriers.CarrierRestrictionData2.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope nat_scope.
Local Open Scope type_scope.

Inductive AxisSide := UnitsOnLeft | UnitsOnRight.
Local Notation L := (first_block 8 8).
Local Notation R := (second_block 8 8).
Definition moving_block side : grid_cell 16 -> grid_cell 8 :=
  match side with UnitsOnLeft => R | UnitsOnRight => L end.
Definition swap_blocks (p : grid_cell 16) : grid_cell 16 := join_blocks 8 8 (R p) (L p).
Definition select_axis side : grid_cell 16 -> grid_cell 16 :=
  match side with UnitsOnLeft => swap_blocks | UnitsOnRight => idmap end.
Definition unit_axis_regions d side :=
  match side with UnitsOnLeft => active_left_unit_region d | UnitsOnRight => active_target_region d end.

Definition flank_free_index n : forall (modes : GridAxisPattern n) p, pattern_flank 127 n modes p ->
  {k : nat & (k < n) * ((grid_lookup n (FixedAxis 64) modes k = FreeAxis) *
    {b : Bool & segment_facet (grid_lookup n (0,false) p k) b})}.
Proof.
  induction n as [|n IH]; intros modes p w; [exact (Empty_rec w)|].
  destruct modes as [mode t]; destruct mode as [|pt].
  - destruct w as [[t'|lo]|hi].
    + destruct (IH t (snd p) t') as [k [bound proof]]. exact (S k; (leq_succ bound,proof)).
    + exact (0; (leq_succ (leq_zero_l n),(idpath,(false;lo)))).
    + exact (0; (leq_succ (leq_zero_l n),(idpath,(true;hi)))).
  - destruct (IH t (snd p) w) as [k [bound proof]]. exact (S k; (leq_succ bound,proof)).
Defined.

Section Wall.
  Context `{Funext} (a : HopfAlgebra) (side : AxisSide).
  Local Notation d := (algebra_dimension a).
  Local Notation A := (unit_axis_regions d side).
  Local Notation m := (moving_block side).
  Local Notation pat := (active_input_pattern d).
  Definition wall_requirement p i b := region_member A p * mesh_facet (m p) i b.
  Definition wall_decision p i b : Decidable (wall_requirement p i b).
  Proof. unfold wall_requirement, mesh_facet. pose proof (region_decision A p) as dec.
    destruct b; exact _. Defined.
  Definition wall_exclusive p i : wall_requirement p i true -> wall_requirement p i false -> Empty :=
    fun s t => segment_facet_exclusive _ (snd s) (snd t).
  Definition unit_carrier p := forced_region a (wall_requirement p) (wall_decision p).
  Local Notation spec p := (forced_spec a (wall_requirement p) (wall_decision p) (wall_exclusive p)).
  Definition unit_solid X p := forced_solid a (wall_requirement p) (wall_decision p) X.
  Definition unit_inside q p (f : face q p) : region_inclusion (unit_carrier q) (unit_carrier p).
  Proof.
    intros z t. destruct (fst (spec q z) t) as [bx [u labels]].
    apply (snd (spec p z)); split; [exact bx|]. split; [exact u|].
    intros i on b [here w]. apply (labels i on b); split.
    - exact (region_closed A q p f here).
    - refine (segment_facet_down _ _ (component_face (m q) (m p) _ i) b w).
      destruct side; [exact (second_block_face 8 8 _ _ f)|exact (first_block_face 8 8 _ _ f)].
  Defined.
  Definition unit_refines p : region_inclusion (output_region a p) (unit_carrier p).
  Proof.
    intros z t. destruct (fst (output_spec a p z) t) as [bx [u labels]].
    apply (snd (spec p z)); split; [exact bx|]. split; [exact u|].
    intros i on b [here w]. apply (labels i on b).
    destruct side; [exact (left_sector_facet d p here i b w)|exact (right_sector_facet d p here i b w)].
  Defined.
  Definition axis_box_parts p (h : region_member A p) :
    in_box 8 (L (select_axis side p)) (pattern_box 127 8 pat) *
      in_box 8 (R (select_axis side p)) (pattern_box 127 8 active_unit_pattern).
  Proof.
    destruct side.
    - destruct (active_unit_slice_boxes active_unit_pattern pat p (fst h)) as [u b].
      exact (b,u).
    - exact (active_unit_slice_boxes pat active_unit_pattern p (fst h)).
  Defined.
  Definition axis_moving_flank p (h : region_member A p) : pattern_flank 127 8 pat (m p).
  Proof.
    destruct side.
    - exact (fst (pattern_wall_membership (@face 16) 127 8 pat R (second_block_face 8 8) p)
        (snd (active_left_into_product d p h))).
    - exact (fst (pattern_wall_membership (@face 16) 127 8 pat L (first_block_face 8 8) p)
        (snd (fst (active_right_into_product d p h)))).
  Defined.
  Definition unit_image : CarrierImage (@face 16) unit_carrier (region_member A) (active_target_region d).
  Proof.
    intros p h z v. destruct (fst (spec p z) v) as [bx [u labels]].
    apply (right_unit_from_block_walls d). split.
    - exact (snd (join_blocks_membership 8 8 z _ _) (bx,u)).
    - apply (snd (pattern_wall_membership (@face 16) 127 8 pat L (first_block_face 8 8) z)).
      destruct (flank_free_index 8 pat _ (axis_moving_flank p h)) as [k [bound [on [b f]]]].
      pose (i := index_axis k). assert (ki : axis_index i = k) by exact (roundtrip_index k bound).
      assert (active : algebra_axis a i = FreeAxis) by (unfold algebra_axis; rewrite ki; exact on).
      assert (mf : mesh_facet (m p) i b).
      { change (segment_facet (component8 (m p) i) b).
        rewrite (component_lookup (0,false) _ i), ki. exact f. }
      assert (edge : segment_facet (component8 (L z) i) b) by exact (labels i active b (h,mf)).
      refine (indexed_flank 127 8 pat (L z) k bound on _).
      rewrite (component_lookup (0,false) _ i), ki in edge.
      destruct b; [exact (inr edge)|exact (inl edge)].
  Defined.
  Definition selected_in_unit_carrier p (h : region_member A p) :
    region_member (unit_carrier p) (select_axis side p).
  Proof.
    destruct (axis_box_parts p h) as [bx u]. apply (snd (spec p _)).
    split; [exact bx|]. split; [exact u|].
    intros i on b [_ w]. destruct side; exact w.
  Defined.
  Definition selected_unit_faces p (h : region_member A p) q (f : face q (select_axis side p)) :=
    region_closed (unit_carrier p) q _ f (selected_in_unit_carrier p h).
End Wall.

