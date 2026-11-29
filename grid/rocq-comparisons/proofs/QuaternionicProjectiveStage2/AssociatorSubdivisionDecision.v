(** Finite decisions for signs on every integer point of a sixteenfold
    old cell.  The proofs enumerate offset coordinates 0..16
    structurally; they do not assume a multiaffine positivity theorem. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core Spaces.Nat.Arithmetic.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts.
From QuaternionicProjectiveStage2 Require Import AssociatorDirectionalBounds
  AssociatorScaledCoordinates AssociatorSubdivisionCharts.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.
Local Notation R := integer_ring.
Local Notation qm := (qproduct R).

Fixpoint decide_bounded_naturals N :
  forall P : nat -> Type, (forall n, Decidable (P n)) ->
    Decidable (forall n, n <= N -> P n).
Proof.
  destruct N as [|N]; intros P test.
  - destruct (test 0) as [yes|no].
    + left. intros n h. rewrite (leq_antisym h (leq_zero_l n)). exact yes.
    + right. intro h. exact (no (h 0 (leq_refl 0))).
  - destruct (decide_bounded_naturals N P test) as [yes|no].
    2: { right. intro h. exact (no (fun n le => h n (leq_succ_r le))). }
    destruct (test (S N)) as [last|no].
    + left. intros n h. destruct (leq_succ_dichotomy h) as [top|lower].
      * rewrite top. exact last.
      * exact (yes n lower).
    + right. intro h. exact (no (h (S N) (leq_refl (S N)))).
Defined.

Fixpoint subdivision_offset_bounds n : grid_vector nat n -> Type0 :=
  match n with
  | O => fun _ => Unit
  | S m => fun v => ((fst v <= 16) * subdivision_offset_bounds m (snd v))%type
  end.

Fixpoint decide_subdivision_offsets n :
  forall P : grid_vector nat n -> Type, (forall v, Decidable (P v)) ->
    Decidable (forall v, subdivision_offset_bounds n v -> P v).
Proof.
  destruct n as [|n]; intros P test.
  - destruct (test tt) as [yes|no].
    + left. intros [] _. exact yes.
    + right. intro h. exact (no (h tt tt)).
  - destruct (decide_bounded_naturals 16
      (fun a => forall v, subdivision_offset_bounds n v -> P (a,v))
      (fun a => decide_subdivision_offsets n (fun v => P (a,v)) (fun v => test (a,v))))
      as [yes|no].
    + left. intros [a v] [ha hv]. exact (yes a ha v hv).
    + right. intro h. apply no. intros a ha v hv. exact (h (a,v) (ha,hv)).
Defined.

Definition subdivision_offset_bounds8_to v (h : subdivision_offset_bounds 8 v) :
  forall i, component8 v i <= 16.
Proof.
  destruct v as [a [b [c [d [e [f [g [h0 []]]]]]]]].
  destruct h as [ha [hb [hc [hd [he [hf [hg [hh []]]]]]]]].
  intros []; assumption.
Defined.

Definition subdivision_offset_bounds8_from v
  (h : forall i, component8 v i <= 16) : subdivision_offset_bounds 8 v.
Proof.
  destruct v as [a [b [c [d [e [f [g [h0 []]]]]]]]].
  exact (h R0,(h R1,(h R2,(h R3,(h R4,(h R5,(h R6,(h R7,tt)))))))).
Defined.

Definition subdivision_sample p (offsets : grid_vector nat 8) i :=
  16 * segment_lo (component8 p i) +
    if snd (component8 p i) then component8 offsets i else 0.

Definition subdivision_sample_inside p offsets (h : subdivision_offset_bounds 8 offsets) :
  sixteenfold_mesh_vertex p (subdivision_sample p offsets).
Proof.
  intro i. pose (hi := subdivision_offset_bounds8_to offsets h i).
  unfold subdivision_sample. destruct (component8 p i) as [a []]; cbn [segment_lo segment_hi fst snd].
  - split; [apply leq_add_r|]. rewrite nat_mul_succ_r.
    exact (nat_add_l_monotone (16 * a) hi).
  - rewrite nat_add_zero_r. exact (leq_refl _,leq_refl _).
Defined.

Definition subdivision_offsets p v :=
  pack8 (fun i => v i-16 * segment_lo (component8 p i)).

Definition subdivision_offsets_bounded p v (hv : sixteenfold_mesh_vertex p v) :
  subdivision_offset_bounds 8 (subdivision_offsets p v).
Proof.
  apply subdivision_offset_bounds8_from. intro i.
  unfold subdivision_offsets. rewrite component_pack8.
  apply (leq_reflects_add_r (16 * segment_lo (component8 p i))).
  rewrite (nat_add_sub_l_cancel (fst (hv i))), nat_add_comm.
  exact (leq_trans (snd (hv i)) (scaled_segment_width 16 (component8 p i))).
Defined.

Definition subdivision_sample_recovers `{Funext} p v (hv : sixteenfold_mesh_vertex p v) :
  subdivision_sample p (subdivision_offsets p v) = v.
Proof.
  apply path_forall. intro i. unfold subdivision_sample, subdivision_offsets.
  rewrite component_pack8. pose proof (hv i) as bounds.
  destruct (component8 p i) as [a []]; cbn [segment_lo segment_hi fst snd] in *.
  - rewrite nat_add_comm. exact (nat_add_sub_l_cancel (fst bounds)).
  - rewrite nat_add_zero_r. exact (leq_antisym (fst bounds) (snd bounds)).
Defined.

Local Definition subdivision_decide_sign b x : Decidable (has_sign b x).
Proof. destruct b,x; cbn; exact _. Defined.

Definition decide_relaxed_binary_sign `{Funext} p q i b :
  Decidable (quaternion_relaxed_binary_sign p q i b).
Proof.
  pose (test := fun a c => has_sign b (quaternion_coordinate
    (qm (refined_quaternion_vertex (subdivision_sample p a))
        (refined_quaternion_vertex (subdivision_sample q c))) i)).
  destruct (decide_subdivision_offsets 8
    (fun a => forall c, subdivision_offset_bounds 8 c -> test a c)
    (fun a => decide_subdivision_offsets 8 (test a) (fun c => subdivision_decide_sign _ _)))
    as [yes|no].
  - left. intros v w hv hw.
    rewrite <- (subdivision_sample_recovers p v hv), <- (subdivision_sample_recovers q w hw).
    exact (yes _ (subdivision_offsets_bounded p v hv) _ (subdivision_offsets_bounded q w hw)).
  - right. intro good. apply no. intros a ha c hc.
    exact (good _ _ (subdivision_sample_inside p a ha) (subdivision_sample_inside q c hc)).
Defined.

Definition decide_relaxed_ternary_sign `{Funext} p q r i b :
  Decidable (quaternion_relaxed_ternary_sign p q r i b).
Proof.
  pose (test := fun a c d => has_sign b (quaternion_coordinate
    (qm (qm (refined_quaternion_vertex (subdivision_sample p a))
            (refined_quaternion_vertex (subdivision_sample q c)))
        (refined_quaternion_vertex (subdivision_sample r d))) i)).
  destruct (decide_subdivision_offsets 8
    (fun a => forall c, subdivision_offset_bounds 8 c ->
      forall d, subdivision_offset_bounds 8 d -> test a c d)
    (fun a => decide_subdivision_offsets 8
      (fun c => forall d, subdivision_offset_bounds 8 d -> test a c d)
      (fun c => decide_subdivision_offsets 8 (test a c) (fun d => subdivision_decide_sign _ _))))
    as [yes|no].
  - left. intros v w u hv hw hu.
    rewrite <- (subdivision_sample_recovers p v hv), <- (subdivision_sample_recovers q w hw),
      <- (subdivision_sample_recovers r u hu).
    exact (yes _ (subdivision_offsets_bounded p v hv) _ (subdivision_offsets_bounded q w hw)
      _ (subdivision_offsets_bounded r u hu)).
  - right. intro good. apply no. intros a ha c hc d hd.
    exact (good _ _ _ (subdivision_sample_inside p a ha)
      (subdivision_sample_inside q c hc) (subdivision_sample_inside r d hd)).
Defined.

Definition sixteenfold_lower p i := 16 * segment_lo (component8 p i).
Definition sixteenfold_lower_inside p : sixteenfold_mesh_vertex p (sixteenfold_lower p) :=
  fun i => (leq_refl _,nat_mul_l_monotone 16 (segment_bounds (component8 p i))).

Definition relaxed_binary_signs_exclusive p q i
  (positive : quaternion_relaxed_binary_sign p q i true)
  (negative : quaternion_relaxed_binary_sign p q i false) : Empty.
Proof.
  pose (a := positive _ _ (sixteenfold_lower_inside p) (sixteenfold_lower_inside q)).
  pose (b := negative _ _ (sixteenfold_lower_inside p) (sixteenfold_lower_inside q)).
  clearbody a b.
  destruct (quaternion_coordinate
    (qm (refined_quaternion_vertex (sixteenfold_lower p)) (refined_quaternion_vertex (sixteenfold_lower q))) i);
    exact a || exact b.
Defined.

Definition relaxed_ternary_signs_exclusive p q r i
  (positive : quaternion_relaxed_ternary_sign p q r i true)
  (negative : quaternion_relaxed_ternary_sign p q r i false) : Empty.
Proof.
  pose (a := positive _ _ _ (sixteenfold_lower_inside p) (sixteenfold_lower_inside q)
    (sixteenfold_lower_inside r)).
  pose (b := negative _ _ _ (sixteenfold_lower_inside p) (sixteenfold_lower_inside q)
    (sixteenfold_lower_inside r)).
  clearbody a b.
  destruct (quaternion_coordinate
    (qm (qm (refined_quaternion_vertex (sixteenfold_lower p)) (refined_quaternion_vertex (sixteenfold_lower q)))
        (refined_quaternion_vertex (sixteenfold_lower r))) i); exact a || exact b.
Defined.

Print Assumptions decide_relaxed_binary_sign.
Print Assumptions decide_relaxed_ternary_sign.
