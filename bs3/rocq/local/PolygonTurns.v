Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet.
From HoTT Require Import Truncations.
From HoTT.Spaces.Finite Require Import Fin.
Require RotationTorsors OctahedralAction OctahedralOrbits DiagonalCharts.
Require Import TorsorCoordinates TorsorInduction.
Require Import SignedFlags.

Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PolygonTurns.
Module R := RotationTorsors.RotationTorsors.
Module OA := OctahedralAction.OctahedralAction.
Module M := OctahedralOrbits.OctahedralOrbits.
Module D := DiagonalCharts.RotatingDiagonal.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

(** Rotate a vertex by one side of the square about the signed pole. *)
Local Definition cycle := OA.third_turn.
Local Definition square_positive (i : OA.axis) (v : OA.vertex) : OA.vertex :=
  match fin_to_nat i with
  | O => cycle (OA.quarter_turn (cycle (cycle v)))
  | S O => cycle (cycle (OA.quarter_turn (cycle v)))
  | _ => OA.quarter_turn v end.
Definition square_next (p v : OA.vertex) :=
  if snd p then square_positive (fst p) v else
    square_positive (fst p) (square_positive (fst p) (square_positive (fst p) v)).
Definition square_equivariant r p v : square_next (R.act r p) (R.act r v) = R.act r (square_next p v).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. OA.each_vertex p. OA.enumerate_by R.all_rot_sound r.
  reflexivity. Qed.
Definition square_reverse p v : square_next (OA.antipode p) (square_next p v)=v.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. OA.each_vertex p. reflexivity. Qed.
Local Definition square_twice_test p v : square_next p (square_next p v) =
  (if BinaryOctahedral.BinaryOctahedral.eqb (fst p) (fst v) then v else OA.antipode v).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. OA.each_vertex p. reflexivity. Qed.
Definition square_twice p v (h : fst p <> fst v) : square_next p (square_next p v)=OA.antipode v.
Proof. rewrite square_twice_test. unfold BinaryOctahedral.BinaryOctahedral.eqb. destruct (dec (fst p=fst v)); [contradiction|reflexivity]. Defined.

(** Conjugate the cyclic permutation of the three columns by the signs
    of the oriented body diagonal. A change of determinant reverses the
    rotation. Composing it with central inversion advances one of the
    six sides in the equatorial hexagon. *)
Local Definition diagonal_sign (p : D.oriented) (i : OA.axis) := BinaryOctahedral.BinaryOctahedral.eqb (snd p) (M.positive (fst p) i).
Local Definition diagonal_matrix (p : D.oriented) (v : OA.vertex) : OA.vertex :=
  (fst v, BinaryOctahedral.BinaryOctahedral.eqb (snd v) (diagonal_sign p (fst v))).
Local Definition determinant (p : D.oriented) :=
  BinaryOctahedral.BinaryOctahedral.eqb (diagonal_sign p OA.x_axis) (BinaryOctahedral.BinaryOctahedral.eqb (diagonal_sign p OA.y_axis) (diagonal_sign p OA.z_axis)).
Definition hex_next (p : D.oriented) (v : OA.vertex) :=
  let w := diagonal_matrix p v in
  OA.antipode (diagonal_matrix p (if determinant p then cycle w else cycle (cycle w))).
Definition opposite (p : D.oriented) : D.oriented := (fst p, negb (snd p)).
Local Ltac each_side p := destruct p as [p [|]]; OA.enumerate_by M.all_diag_sound p.
Definition hex_equivariant r p v : hex_next (D.act r p) (R.act r v)=R.act r (hex_next p v).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. each_side p; OA.enumerate_by R.all_rot_sound r; reflexivity. Qed.
Definition hex_reverse p v : hex_next (opposite p) (hex_next p v)=v.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. each_side p; reflexivity. Qed.
Definition hex_thrice p v : hex_next p (hex_next p (hex_next p v)) = OA.antipode v.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.each_vertex v. each_side p; reflexivity. Qed.

Definition square_vertex_turn (T : R.base) (p v : R.vertices T) : R.vertices T.
Proof. exists (fun t => square_next (p.1 t) (v.1 t)). intros r t.
  rewrite (p.2 r t), (v.2 r t). apply square_equivariant.
Defined.
Definition hex_vertex_turn (T : R.base) (p : D.faces T) (v : R.vertices T) : R.vertices T.
Proof. exists (fun t => hex_next (p.1 t) (v.1 t)). intros r t.
  rewrite (p.2 r t), (v.2 r t). apply hex_equivariant.
Defined.

(** The unsigned third axis is independent of the frame used to compute
    it. At a marked axis it interchanges the other two axes. *)
Local Definition third (i j : OA.axis) := if BinaryOctahedral.BinaryOctahedral.eqb i j then i else
  if orb (BinaryOctahedral.BinaryOctahedral.eqb i OA.x_axis) (BinaryOctahedral.BinaryOctahedral.eqb j OA.x_axis) then
    if orb (BinaryOctahedral.BinaryOctahedral.eqb i OA.y_axis) (BinaryOctahedral.BinaryOctahedral.eqb j OA.y_axis) then OA.z_axis else OA.y_axis
  else OA.x_axis.
Local Ltac each_axis i := OA.enumerate_by (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3) i.
Local Definition third_equivariant r i j : third (R.act_axis r i) (R.act_axis r j)=R.act_axis r (third i j).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_axis j. each_axis i. OA.enumerate_by R.all_rot_sound r.
  reflexivity. Qed.
Local Definition third_square i j : third i (third i j)=j.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_axis j. each_axis i. reflexivity. Qed.
Local Definition third_first i j : BinaryOctahedral.BinaryOctahedral.eqb (third i j) i=BinaryOctahedral.BinaryOctahedral.eqb i j.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_axis j. each_axis i. reflexivity. Qed.
Local Definition third_second i j : BinaryOctahedral.BinaryOctahedral.eqb (third i j) j=BinaryOctahedral.BinaryOctahedral.eqb i j.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_axis j. each_axis i. reflexivity. Qed.
Local Definition third_exhaust i j k :
  orb (BinaryOctahedral.BinaryOctahedral.eqb i j) (orb (BinaryOctahedral.BinaryOctahedral.eqb k i) (orb (BinaryOctahedral.BinaryOctahedral.eqb k j) (BinaryOctahedral.BinaryOctahedral.eqb k (third i j)))) = true.
Proof. each_axis k. each_axis j. each_axis i. reflexivity. Qed.
Definition remaining_axis (T : R.base) (i j : R.axes T) : R.axes T.
Proof. exists (fun t => third (i.1 t) (j.1 t)). intros r t. rewrite (i.2 r t), (j.2 r t).
  apply third_equivariant.
Defined.

Section OrientedIncidences.
Context `{Univalence} (T : R.base).
Local Definition axis_chart t := evaluate_at (G:=R.rotation_group) R.act_axis (fun _ => 1) R.axis_product T t.
Local Definition signed_chart t := evaluate_at (G:=R.rotation_group) R.act (fun _ => 1) R.action_product T t.
Local Definition axis0 (i : R.axes T) (j : other_axis (R.axes T) i) (t : T.1.1) : i.1 t <> j.1.1 t :=
  fun h => j.2 ((equiv_inj (axis_chart t) h)^).
Local Definition third_apart i j (h : i <> j) : third i j <> i.
Proof. intro e. pose proof (third_first i j) as d. rewrite e in d. unfold BinaryOctahedral.BinaryOctahedral.eqb in d.
  destruct (dec (i=i)) as [a|a], (dec (i=j)) as [b|b]; try contradiction. discriminate d.
Defined.
Definition complement (i : R.axes T) (j : other_axis (R.axes T) i) : other_axis (R.axes T) i.
Proof.
  exists (remaining_axis T i j.1). intro p. simple refine (Trunc_rec _ (torsor_inhabited T)).
  intro t. exact (third_apart _ _ (axis0 i j t) (ap (axis_chart t) p)).
Defined.
Definition complement_squared i (j : other_axis (R.axes T) i) : complement i (complement i j)=j.
Proof. apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t. apply third_square. Defined.
Definition complement_apart i (j : other_axis (R.axes T) i) : complement i j<>j.
Proof.
  intro p. simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  pose (a := i.1 t). pose (b := j.1.1 t).
  pose (d := third_second a b). apply (axis0 i j t), BinaryOctahedral.BinaryOctahedral.eqb_sound.
  change (BinaryOctahedral.BinaryOctahedral.eqb a b=true). rewrite <- d.
  change (BinaryOctahedral.BinaryOctahedral.eqb (third a b) b=true). pose proof (ap (axis_chart t) (ap pr1 p)) as h.
  change (third a b=b) in h. rewrite h.
  unfold BinaryOctahedral.BinaryOctahedral.eqb. destruct (dec (b=b)) as [ok|bad]; [reflexivity|contradiction (bad 1)].
Defined.
Definition complement_exhaust i (j k : other_axis (R.axes T) i) (ne : k<>j) : k=complement i j.
Proof.
  apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t.
  pose (a := i.1 t). pose (b := j.1.1 t). pose (x := k.1.1 t).
  assert (d0 : x<>a) by (intro h; exact (axis0 i k t h^)).
  assert (d1 : x<>b) by (intro h; exact (ne (path_sigma_hprop _ _ (equiv_inj (axis_chart t) h)))).
  pose proof (third_exhaust a b x) as w. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. change (BinaryOctahedral.BinaryOctahedral.eqb x (third a b)=true).
  pose proof (axis0 i j t) as ab. change (a<>b) in ab.
  unfold BinaryOctahedral.BinaryOctahedral.eqb in w |- *. destruct (dec (a=b)), (dec (x=a)), (dec (x=b)); try contradiction. exact w.
Defined.

Local Definition frame_value (u v w : R.vertices T) (t : T.1.1) := R.positive_frame (u.1 t) (v.1 t) (w.1 t).
Local Definition frame_constant (u v w : R.vertices T) (q r : T.1.1) : frame_value u v w r=frame_value u v w q.
Proof.
  pose (g := displacement T q r). rewrite <- (eisretr (torsor_orbit T q) r).
  change (R.positive_frame (u.1 (torsor_action T g q)) (v.1 (torsor_action T g q)) (w.1 (torsor_action T g q)) =
    R.positive_frame (u.1 q) (v.1 q) (w.1 q)).
  unfold torsor_action. rewrite (u.2 g q), (v.2 g q), (w.2 g q). apply R.preserves_orientation.
Defined.
Local Definition common_orientation (u v w : R.vertices T) : {b : Bool & forall q, frame_value u v w q=b}.
Proof.
  assert (s : IsHProp {b : Bool & forall q, frame_value u v w q=b}).
  { apply hprop_allpath. intros [a h] [b j]. apply path_sigma_hprop.
    simple refine (Trunc_rec _ (torsor_inhabited T)). intro r. exact ((h r)^ @ j r). }
  simple refine (Trunc_rec _ (torsor_inhabited T)). intro q. exists (frame_value u v w q).
  exact (frame_constant u v w q).
Defined.
Definition orientation (u v w : R.vertices T) := (common_orientation u v w).1.
Definition orientation_at (u v w : R.vertices T) (q : T.1.1) : frame_value u v w q = orientation u v w :=
  (common_orientation u v w).2 q.
End OrientedIncidences.

Local Definition hex_axis (p : D.oriented) (j : OA.axis) := fst (hex_next p (j,true)).
Local Definition hex_axis_equivariant r p j : hex_axis (D.act r p) (R.act_axis r j)=R.act_axis r (hex_axis p j).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_axis j. each_side p; OA.enumerate_by R.all_rot_sound r; reflexivity. Qed.
Local Definition hex_axis_free p j : BinaryOctahedral.BinaryOctahedral.eqb (hex_axis p j) j=false.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_axis j. each_side p; reflexivity. Qed.
Local Definition hex_axis_third p j : third j (hex_axis p j)=hex_axis p (hex_axis p j).
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_axis j. each_side p; reflexivity. Qed.
Local Definition hex_axis_three p j : hex_axis p (hex_axis p (hex_axis p j))=j.
Proof. apply BinaryOctahedral.BinaryOctahedral.eqb_sound. each_axis j. each_side p; reflexivity. Qed.
Definition axis_cycle (T : R.base) (p : D.faces T) (j : R.axes T) : R.axes T.
Proof.
  exists (fun t => hex_axis (p.1 t) (j.1 t)). intros r t. rewrite (p.2 r t), (j.2 r t).
  apply hex_axis_equivariant.
Defined.
Section DiagonalCycle.
Context `{Univalence} (T : R.base) (p : D.faces T).
Local Notation next := (axis_cycle T p).
Definition cycle_free (j : R.axes T) : next j <> j.
Proof.
  intro h. simple refine (Trunc_rec _ (torsor_inhabited T)). intro t.
  pose proof (ap (axis_chart T t) h) as e. change (hex_axis (p.1 t) (j.1 t)=j.1 t) in e.
  pose proof (hex_axis_free (p.1 t) (j.1 t)) as neq. unfold BinaryOctahedral.BinaryOctahedral.eqb in neq.
  destruct (dec (hex_axis (p.1 t) (j.1 t)=j.1 t)); [discriminate neq|contradiction].
Defined.
Definition cycle_three (j : R.axes T) : next (next (next j))=j.
Proof. apply path_sigma_hprop, path_forall. intro t. apply hex_axis_three. Defined.
Definition cycle_other (j : R.axes T) : other_axis (R.axes T) j := (next j;cycle_free j).
Definition cycle_third (j : R.axes T) : (complement T j (cycle_other j)).1 = next (next j).
Proof. apply path_sigma_hprop, path_forall. intro t. apply hex_axis_third. Defined.
End DiagonalCycle.
End PolygonTurns.
