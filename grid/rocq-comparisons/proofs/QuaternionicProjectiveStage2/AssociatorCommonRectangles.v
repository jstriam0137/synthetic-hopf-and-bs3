(** Common relaxed target rectangles for coarse and subdivided readers.

    A relaxed sign is required at every integer point of the sixteenfold
    old source cells.  Hence it is an old corner sign, and it is a sign
    on every contained fine cell.  Both corresponding target rectangles
    include into this same solid rectangle.  No claim is made that all
    old corner signs persist on subdivisions. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.GridBlocks
  Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.ActiveGrid Geometry.ActiveSigns
  Geometry.ActiveUnitInclusions Geometry.ActiveUnitBoxes Geometry.FacetRectangle
  Algebra.FiniteAlgebra Algebra.AlgebraUnitSectors Cochains.RegionCovers Carriers.ArithmeticCarrier.
Require Import QuaternionicAssociativity.FiniteQuaternionCoordinates.
From QuaternionicProjectiveStage2 Require Import GridVertices AssociatorDirectionalBounds
  AssociatorDirectionalChart AssociatorRefinedBinary AssociatorTernaryGrid AssociatorTernaryCarrier
  AssociatorScaledCoordinates AssociatorCylinderCells AssociatorSubdivisionCharts
  AssociatorSubdivisionDecision.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).
Local Notation qs := (qscale R).
Local Notation op := (oct_product R).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Definition scaled_old_vertex p v (hv : mesh_vertex p v) :
  sixteenfold_mesh_vertex p (fun i => (16*v i)%nat) :=
  fun i => (nat_mul_l_monotone 16 (fst (hv i)),nat_mul_l_monotone 16 (snd (hv i))).

Lemma refined_scaled_old_vertex v :
  refined_quaternion_vertex (fun i => (16*v i)%nat) = refine_quaternion16 (fst (vertex_oct v)).
Proof.
  apply quaternion_ext.
  - exact (refined_scaled_coordinate v Q0)^.
  - exact (refined_scaled_coordinate v Q1)^.
  - exact (refined_scaled_coordinate v Q2)^.
  - exact (refined_scaled_coordinate v Q3)^.
Qed.

Lemma quaternion_scaled_ternary_sign k b (x y z : H4) i :
  has_sign b (quaternion_coordinate
    (qm (qm (qs (int_of_nat (S k)) x) (qs (int_of_nat (S k)) y))
        (qs (int_of_nat (S k)) z)) i) =
  has_sign b (quaternion_coordinate (qm (qm x y) z) i).
Proof.
  repeat first [rewrite qproduct_scale_l | rewrite qproduct_scale_r].
  repeat rewrite quaternion_scale_preserves_sign. reflexivity.
Qed.

Definition relaxed_binary_implies_original p q
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box) i b
  (sign : quaternion_relaxed_binary_sign p q i b) :
  cell_sign p q (quaternion_grid_axis i) b.
Proof.
  intros v w hv hw.
  pose proof (sign _ _ (scaled_old_vertex p v hv) (scaled_old_vertex q w hw)) as s.
  rewrite !refined_scaled_old_vertex in s.
  rewrite <- quaternion_fst_coordinate,
    (supported_quaternion_product_fst _ _
      (quaternion_mesh_vertex_support p hp v hv) (quaternion_mesh_vertex_support q hq w hw)).
  exact (transport idmap (quaternion_scaled_product_sign 15 b _ _ i) s).
Defined.

Definition relaxed_ternary_implies_original p q r
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (hr : in_box 8 r quaternion_box) i b
  (sign : quaternion_relaxed_ternary_sign p q r i b) :
  quaternion_ternary_sign p q r (quaternion_grid_axis i) b.
Proof.
  intros v w u hv hw hu.
  pose proof (sign _ _ _ (scaled_old_vertex p v hv) (scaled_old_vertex q w hw)
    (scaled_old_vertex r u hu)) as s.
  rewrite !refined_scaled_old_vertex in s.
  pose (sx := quaternion_mesh_vertex_support p hp v hv).
  pose (sy := quaternion_mesh_vertex_support q hq w hw).
  pose (sz := quaternion_mesh_vertex_support r hr u hu).
  rewrite <- quaternion_fst_coordinate,
    (supported_quaternion_product_fst _ _ (supported_product QuaternionAlgebra _ _ sx sy) sz),
    (supported_quaternion_product_fst _ _ sx sy).
  exact (transport idmap (quaternion_scaled_ternary_sign 15 b _ _ _ i) s).
Defined.

Definition refined_binary_cell_sign p q i b :=
  forall v w, mesh_vertex p v -> mesh_vertex q w ->
    has_sign b (quaternion_coordinate (qm (refined_quaternion_vertex v) (refined_quaternion_vertex w)) i).
Definition refined_ternary_cell_sign p q r i b :=
  forall v w u, mesh_vertex p v -> mesh_vertex q w -> mesh_vertex r u ->
    has_sign b (quaternion_coordinate
      (qm (qm (refined_quaternion_vertex v) (refined_quaternion_vertex w)) (refined_quaternion_vertex u)) i).

Definition decide_mesh_vertices `{Funext} p (P : (Axis -> nat) -> Type0)
  (test : forall v, Decidable (P v)) : Decidable (forall v, mesh_vertex p v -> P v).
Proof.
  destruct (grid_decide_corners 8 (fun f => P (corner p f)) (fun f => test (corner p f))) as [yes|no].
  - left. intros v hv. destruct (vertex_is_corner p v hv) as [f e].
    exact (transport P e (yes f)).
  - right. intro h. apply no. intro f. exact (h (corner p f) (corner_is_vertex p f)).
Defined.
Local Definition common_decide_sign b x : Decidable (has_sign b x).
Proof. destruct b,x; cbn; exact _. Defined.

Definition decide_refined_binary_sign `{Funext} p q i b : Decidable (refined_binary_cell_sign p q i b).
Proof.
  pose (test := fun v w => has_sign b (quaternion_coordinate
    (qm (refined_quaternion_vertex v) (refined_quaternion_vertex w)) i)).
  destruct (decide_mesh_vertices p
    (fun v => forall w, mesh_vertex q w -> test v w)
    (fun v => decide_mesh_vertices q (test v) (fun w => common_decide_sign _ _))) as [yes|no].
  - left. intros v w hv hw. exact (yes v hv w hw).
  - right. intro good. apply no. intros v hv w hw. exact (good v w hv hw).
Defined.
Definition decide_refined_ternary_sign `{Funext} p q r i b : Decidable (refined_ternary_cell_sign p q r i b).
Proof.
  pose (test := fun v w u => has_sign b (quaternion_coordinate
    (qm (qm (refined_quaternion_vertex v) (refined_quaternion_vertex w))
      (refined_quaternion_vertex u)) i)).
  destruct (decide_mesh_vertices p
    (fun v => forall w, mesh_vertex q w -> forall u, mesh_vertex r u -> test v w u)
    (fun v => decide_mesh_vertices q
      (fun w => forall u, mesh_vertex r u -> test v w u)
      (fun w => decide_mesh_vertices r (test v w) (fun u => common_decide_sign _ _)))) as [yes|no].
  - left. intros v w u hv hw hu. exact (yes v hv w hw u hu).
  - right. intro good. apply no. intros v hv w hw u hu. exact (good v w u hv hw hu).
Defined.

Definition refined_binary_exclusive p q i (a : refined_binary_cell_sign p q i true)
  (b : refined_binary_cell_sign p q i false) : Empty.
Proof.
  pose (x := a _ _ (lower_is_vertex p) (lower_is_vertex q)).
  pose (y := b _ _ (lower_is_vertex p) (lower_is_vertex q)). clearbody x y.
  destruct (quaternion_coordinate
    (qm (refined_quaternion_vertex (lower_corner p)) (refined_quaternion_vertex (lower_corner q))) i);
    exact x || exact y.
Defined.
Definition refined_ternary_exclusive p q r i (a : refined_ternary_cell_sign p q r i true)
  (b : refined_ternary_cell_sign p q r i false) : Empty.
Proof.
  pose (x := a _ _ _ (lower_is_vertex p) (lower_is_vertex q) (lower_is_vertex r)).
  pose (y := b _ _ _ (lower_is_vertex p) (lower_is_vertex q) (lower_is_vertex r)). clearbody x y.
  destruct (quaternion_coordinate
    (qm (qm (refined_quaternion_vertex (lower_corner p)) (refined_quaternion_vertex (lower_corner q)))
        (refined_quaternion_vertex (lower_corner r))) i); exact x || exact y.
Defined.

Definition lift_quaternion_requirement (P : QuaternionAxis -> Bool -> Type0) i b :=
  match i with R0 => P Q0 b | R1 => P Q1 b | R2 => P Q2 b | R3 => P Q3 b | _ => Empty end.
Definition decide_lift_quaternion_requirement (P : QuaternionAxis -> Bool -> Type0)
  (test : forall i b, Decidable (P i b)) i b :
  Decidable (lift_quaternion_requirement P i b).
Proof. destruct i; try apply test; right; exact idmap. Defined.
Definition lift_quaternion_exclusive (P : QuaternionAxis -> Bool -> Type0)
  (exclusive : forall i, P i true -> P i false -> Empty) i :
  lift_quaternion_requirement P i true -> lift_quaternion_requirement P i false -> Empty.
Proof. destruct i; try apply exclusive; intros x _; exact x. Defined.
Definition lift_quaternion_implication (P Q : QuaternionAxis -> Bool -> Type0)
  (h : forall i b, Q i b -> P i b) i b :
  lift_quaternion_requirement Q i b -> lift_quaternion_requirement P i b.
Proof. destruct i; try apply h; exact idmap. Defined.
Definition lift_quaternion_at (P : QuaternionAxis -> Bool -> Type0) i b (h : P i b) :
  lift_quaternion_requirement P (quaternion_grid_axis i) b.
Proof. destruct i; exact h. Defined.

Section Forced.
  Context `{Funext}.
  Definition quaternion_forced_region (P : QuaternionAxis -> Bool -> Type0)
    (test : forall i b, Decidable (P i b))
    (exclusive : forall i, P i true -> P i false -> Empty) :=
    forced_region QuaternionAlgebra (lift_quaternion_requirement P)
      (decide_lift_quaternion_requirement P test).
  Definition quaternion_forced_solid (P : QuaternionAxis -> Bool -> Type0)
    (test : forall i b, Decidable (P i b))
    (exclusive : forall i, P i true -> P i false -> Empty) X :=
    forced_solid QuaternionAlgebra (lift_quaternion_requirement P)
      (decide_lift_quaternion_requirement P test) X.
  Definition quaternion_forced_spec P test exclusive z :=
    forced_spec QuaternionAlgebra (lift_quaternion_requirement P)
      (decide_lift_quaternion_requirement P test) (lift_quaternion_exclusive P exclusive) z.

  Definition quaternion_forced_inclusion (P Q : QuaternionAxis -> Bool -> Type0) tp tq ep eq
    (h : forall i b, Q i b -> P i b) :
    region_inclusion (quaternion_forced_region P tp ep) (quaternion_forced_region Q tq eq).
  Proof.
    intros z hz. destruct (fst (quaternion_forced_spec P tp ep z) hz) as [box [unit facets]].
    apply (snd (quaternion_forced_spec Q tq eq z)). split; [exact box|].
    split; [exact unit|]. intros i free b sign.
    exact (facets i free b (lift_quaternion_implication P Q h i b sign)).
  Defined.

  Definition quaternion_forced_image (P : QuaternionAxis -> Bool -> Type0) test exclusive
    (chart : {i : QuaternionAxis & {b : Bool & P i b}}) :
    region_inclusion (quaternion_forced_region P test exclusive) (active_target_region 3).
  Proof.
    intros z hz. destruct (fst (quaternion_forced_spec P test exclusive z) hz) as [box [unit facets]].
    split.
    - change (in_box 16 z (pattern_box 127 16
        (join_blocks 8 8 (active_input_pattern 3) active_unit_pattern))).
      rewrite (joined_pattern_box 127 8 8 (active_input_pattern 3) active_unit_pattern).
      exact (snd (join_blocks_membership 8 8 z _ _) (box,unit)).
    - apply (snd (pattern_wall_membership (@face 16) 127 16 (active_target_pattern 3)
        idmap (fun _ _ h => h) z)).
      apply (inject_first_flank 127 8 8 (active_input_pattern 3) active_unit_pattern z).
      destruct chart as [i [b sign]].
      assert (free : algebra_axis QuaternionAlgebra (quaternion_grid_axis i) = FreeAxis)
        by (destruct i; reflexivity).
      assert (bound : axis_index (quaternion_grid_axis i) < 8) by (destruct i; exact _).
      refine (indexed_flank 127 8 (active_input_pattern 3) (first_block 8 8 z)
        (axis_index (quaternion_grid_axis i)) bound free _).
      pose proof (facets _ free b (lift_quaternion_at P i b sign)) as facet.
      unfold mesh_facet in facet. rewrite (component_lookup (0,false) _ _) in facet.
      destruct b; [exact (inr facet)|exact (inl facet)].
  Defined.

  Definition relaxed_binary_region p q := quaternion_forced_region
    (quaternion_relaxed_binary_sign p q) (decide_relaxed_binary_sign p q) (relaxed_binary_signs_exclusive p q).
  Definition relaxed_ternary_region p q r := quaternion_forced_region
    (quaternion_relaxed_ternary_sign p q r) (decide_relaxed_ternary_sign p q r) (relaxed_ternary_signs_exclusive p q r).
  Definition refined_binary_region p q := quaternion_forced_region
    (refined_binary_cell_sign p q) (decide_refined_binary_sign p q) (refined_binary_exclusive p q).
  Definition refined_ternary_region p q r := quaternion_forced_region
    (refined_ternary_cell_sign p q r) (decide_refined_ternary_sign p q r) (refined_ternary_exclusive p q r).

  Definition relaxed_binary_solid X p q := quaternion_forced_solid
    (quaternion_relaxed_binary_sign p q) (decide_relaxed_binary_sign p q) (relaxed_binary_signs_exclusive p q) X.
  Definition relaxed_ternary_solid X p q r := quaternion_forced_solid
    (quaternion_relaxed_ternary_sign p q r) (decide_relaxed_ternary_sign p q r) (relaxed_ternary_signs_exclusive p q r) X.

  Definition relaxed_binary_monotone p q p' q' (fp : face p' p) (fq : face q' q) :
    region_inclusion (relaxed_binary_region p' q') (relaxed_binary_region p q) :=
    quaternion_forced_inclusion _ _ _ _ _ _ (relaxed_binary_sign_subface p q p' q' fp fq).
  Definition relaxed_ternary_monotone p q r p' q' r'
    (fp : face p' p) (fq : face q' q) (fr : face r' r) :
    region_inclusion (relaxed_ternary_region p' q' r') (relaxed_ternary_region p q r) :=
    quaternion_forced_inclusion _ _ _ _ _ _ (relaxed_ternary_sign_subface p q r p' q' r' fp fq fr).

  Definition relaxed_binary_image p q hp hq wp wq :
    region_inclusion (relaxed_binary_region p q) (active_target_region 3) :=
    quaternion_forced_image _ _ _ (quaternion_relaxed_binary_chart p q hp hq wp wq).
  Definition relaxed_ternary_image p q r hp hq hr wp wq wr :
    region_inclusion (relaxed_ternary_region p q r) (active_target_region 3) :=
    quaternion_forced_image _ _ _ (quaternion_relaxed_ternary_chart p q r hp hq hr wp wq wr).

  Definition original_binary_into_relaxed p
    (hp : in_box 8 (first_block 8 8 p) quaternion_box)
    (hq : in_box 8 (second_block 8 8 p) quaternion_box) :
    region_inclusion (output_region QuaternionAlgebra p)
      (relaxed_binary_region (first_block 8 8 p) (second_block 8 8 p)).
  Proof.
    intros z hz. destruct (fst (output_spec QuaternionAlgebra p z) hz) as [box [unit facets]].
    apply (snd (quaternion_forced_spec _ _
      (relaxed_binary_signs_exclusive (first_block 8 8 p) (second_block 8 8 p)) z)).
    split; [exact box|].
    split; [exact unit|]. intros i free b sign. apply (facets i free b).
    destruct i; try exact (Empty_rec sign);
      exact (relaxed_binary_implies_original _ _ hp hq _ b sign).
  Defined.

  Definition original_ternary_into_relaxed p q r
    (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
    (hr : in_box 8 r quaternion_box) :
    region_inclusion (ternary_output_region p q r) (relaxed_ternary_region p q r).
  Proof.
    intros z hz. destruct (fst (ternary_output_spec p q r z) hz) as [box [unit facets]].
    apply (snd (quaternion_forced_spec _ _ (relaxed_ternary_signs_exclusive p q r) z)).
    split; [exact box|].
    split; [exact unit|]. intros i free b sign. apply (facets i free b).
    destruct i; try exact (Empty_rec sign);
      exact (relaxed_ternary_implies_original p q r hp hq hr _ b sign).
  Defined.

  Definition refined_binary_into_relaxed p q fx fy
    (ix : sixteenfold_cell_inclusion p fx) (iy : sixteenfold_cell_inclusion q fy) :
    region_inclusion (refined_binary_region fx fy) (relaxed_binary_region p q).
  Proof.
    apply quaternion_forced_inclusion. intros i b sign v w hv hw.
    exact (sign v w (sixteenfold_cell_vertex p fx ix v hv) (sixteenfold_cell_vertex q fy iy w hw)).
  Defined.

  Definition refined_ternary_into_relaxed p q r fx fy fz
    (ix : sixteenfold_cell_inclusion p fx) (iy : sixteenfold_cell_inclusion q fy)
    (iz : sixteenfold_cell_inclusion r fz) :
    region_inclusion (refined_ternary_region fx fy fz) (relaxed_ternary_region p q r).
  Proof.
    apply quaternion_forced_inclusion. intros i b sign v w u hv hw hu.
    exact (sign v w u (sixteenfold_cell_vertex p fx ix v hv)
      (sixteenfold_cell_vertex q fy iy w hw) (sixteenfold_cell_vertex r fz iz u hu)).
  Defined.
End Forced.

Print Assumptions relaxed_ternary_solid.
Print Assumptions original_binary_into_relaxed.
Print Assumptions original_ternary_into_relaxed.
Print Assumptions refined_binary_into_relaxed.
Print Assumptions refined_ternary_into_relaxed.
