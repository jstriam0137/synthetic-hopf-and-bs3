(** Common signed charts on whole sixteenfold subdivisions of old
    quaternion source cells, rather than on just their old vertices. *)
From HoTT Require Import Basics Types Spaces.Int Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts Geometry.PinnedRectangles
  Geometry.ActiveGrid Geometry.ActiveSigns Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalChart.
Require Import QuaternionicProjectiveStage2.AssociatorFineChart.
Require Import QuaternionicProjectiveStage2.AssociatorRefinedBinary.
Require Import QuaternionicProjectiveStage2.AssociatorScaledCoordinates.
Require Import QuaternionicProjectiveStage2.AssociatorTernaryGrid.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation H4 := (quaternion R).
Local Notation qm := (qproduct R).
Local Notation qs := (qscale R).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Lemma quaternion_subdivision_error N D :
  (8 * (D * N * N) + 8 * (N * D * N)) + 8 * (N * N * D) = 24 * (D * (N * N)).
Proof.
  rewrite (nat_mul_comm N D), (nat_mul_comm (N * N) D), <- !(nat_mul_assoc D N N).
  cbn [nat_mul]. rewrite ?nat_add_zero_r.
  repeat rewrite nat_add_assoc. reflexivity.
Qed.

Theorem quaternion_ternary_subdivision_variation N D (x x' y y' z z' : H4)
  (hx' : quaternion_cube N x')
  (hy : quaternion_cube N y) (hy' : quaternion_cube N y')
  (hz : quaternion_cube N z)
  (dx : quaternion_near D x x') (dy : quaternion_near D y y')
  (dz : quaternion_near D z z') :
  quaternion_near (24 * (D * (N * N))) (qm (qm x y) z) (qm (qm x' y') z').
Proof.
  intro i. unfold delta.
  rewrite <- quaternion_difference_coordinate, quaternion_ternary_difference,
    !quaternion_add_coordinate.
  refine (transport (fun t => _ <= t) (quaternion_subdivision_error N D) _).
  refine (leq_trans (magnitude_add _ _) (nat_add_monotone _ _)).
  - refine (leq_trans (magnitude_add _ _) (nat_add_monotone _ _)).
    + exact (quaternion_ternary_coordinate_bound D N N _ y z
        (quaternion_difference_cube D x x' dx) hy hz i).
    + exact (quaternion_ternary_coordinate_bound N D N x' _ z hx'
        (quaternion_difference_cube D y y' dy) hz i).
  - exact (quaternion_ternary_coordinate_bound N N D x' y' _ hx' hy'
      (quaternion_difference_cube D z z' dz) i).
Qed.

Local Lemma subdivision_sq_scale n m : sq (n * m) = sq n * sq m.
Proof.
  unfold sq.
  rewrite <- (nat_mul_assoc n m (n * m)), (nat_mul_assoc m n m),
    (nat_mul_comm m n), <- (nat_mul_assoc n m m).
  apply nat_mul_assoc.
Qed.

Lemma quaternion_ternary_subdivision_gap N D (wide : 48 * D < N) :
  4 * sq (24 * (D * sq N)) < sq (sq N) * sq N.
Proof.
  rewrite (subdivision_sq_scale 24 (D * sq N)), (subdivision_sq_scale D (sq N)),
    (nat_mul_assoc 4 (sq 24) (sq D * sq (sq N))),
    (nat_mul_assoc (4 * sq 24) (sq D) (sq (sq N))).
  change (4 * sq 24) with (sq 2 * sq 24).
  rewrite <- (subdivision_sq_scale 2 24), <- (subdivision_sq_scale 48 D),
    (nat_mul_comm (sq (sq N)) (sq N)).
  apply (nat_mul_r_strictly_monotone (l:=0) (sq (sq N))).
  - assert (positive : 0 < N) by exact (leq_trans (leq_succ (leq_zero_l _)) wide).
    pose (square_positive := nat_mul_strictly_monotone positive positive).
    exact (nat_mul_strictly_monotone square_positive square_positive).
  - exact (nat_mul_strictly_monotone wide wide).
Qed.

Definition quaternion_ternary_subdivision_chart N D (wide : 48 * D < N)
  (x y z : H4) ix iy iz (hy : quaternion_cube N y) (hz : quaternion_cube N z)
  (bx : N <= magnitude (quaternion_coordinate x ix))
  (by_ : N <= magnitude (quaternion_coordinate y iy))
  (bz : N <= magnitude (quaternion_coordinate z iz)) :
  {i : QuaternionAxis & {b : Bool & forall x' y' z',
    quaternion_cube N x' -> quaternion_cube N y' ->
    quaternion_near D x x' -> quaternion_near D y y' -> quaternion_near D z z' ->
    has_sign b (quaternion_coordinate (qm (qm x' y') z') i)}}.
Proof.
  destruct (quaternion_ternary_margin N (24 * (D * sq N)) x y z ix iy iz
    bx by_ bz (quaternion_ternary_subdivision_gap N D wide)) as [i big].
  exists i, (positive_sign (quaternion_coordinate (qm (qm x y) z) i)).
  intros x' y' z' hx' hy' dx dy dz.
  exact (margin_keeps_sign _ _ _ big
    (quaternion_ternary_subdivision_variation N D x x' y y' z z' hx' hy hy' hz dx dy dz i)).
Defined.

Definition quaternion_relaxed_binary_sign p q i b :=
  forall v w, sixteenfold_mesh_vertex p v -> sixteenfold_mesh_vertex q w ->
    has_sign b (quaternion_coordinate (qm (refined_quaternion_vertex v) (refined_quaternion_vertex w)) i).

Definition quaternion_relaxed_ternary_sign p q r i b :=
  forall v w u, sixteenfold_mesh_vertex p v -> sixteenfold_mesh_vertex q w ->
    sixteenfold_mesh_vertex r u ->
    has_sign b (quaternion_coordinate
      (qm (qm (refined_quaternion_vertex v) (refined_quaternion_vertex w)) (refined_quaternion_vertex u)) i).

Definition quaternion_relaxed_binary_chart p q
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q) :
  {i : QuaternionAxis & {b : Bool & quaternion_relaxed_binary_sign p q i b}}.
Proof.
  destruct (quaternion_refined_binary_grid_chart p q hp hq wp wq) as [i [b [old good]]].
  exists i,b. intros v w hv hw.
  exact (fst (good _ _
    (sixteenfold_vertex_cube p (active_mesh_range 3 p hp) v hv)
    (sixteenfold_vertex_near p v hv) (sixteenfold_vertex_near q w hw))).
Defined.

Definition quaternion_relaxed_ternary_chart p q r
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (hr : in_box 8 r quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q)
  (wr : pattern_flank 127 8 (active_input_pattern 3) r) :
  {i : QuaternionAxis & {b : Bool & quaternion_relaxed_ternary_sign p q r i b}}.
Proof.
  destruct (quaternion_mesh_wall p hp wp) as [ix bx].
  destruct (quaternion_mesh_wall q hq wq) as [iy by_].
  destruct (quaternion_mesh_wall r hr wr) as [iz bz].
  destruct (quaternion_ternary_subdivision_chart 1024 16 (_ : 48 * 16 < 1024)
    (refine_quaternion16 (fst (vertex_oct (lower_corner p))))
    (refine_quaternion16 (fst (vertex_oct (lower_corner q))))
    (refine_quaternion16 (fst (vertex_oct (lower_corner r)))) ix iy iz
    (refine_quaternion16_cube _ (quaternion_mesh_cube q hq _ (lower_is_vertex q)))
    (refine_quaternion16_cube _ (quaternion_mesh_cube r hr _ (lower_is_vertex r)))
    (refine_quaternion16_wall _ ix bx) (refine_quaternion16_wall _ iy by_)
    (refine_quaternion16_wall _ iz bz)) as [i [b good]].
  exists i,b. intros v w u hv hw hu.
  exact (good _ _ _
    (sixteenfold_vertex_cube p (active_mesh_range 3 p hp) v hv)
    (sixteenfold_vertex_cube q (active_mesh_range 3 q hq) w hw)
    (sixteenfold_vertex_near p v hv) (sixteenfold_vertex_near q w hw)
    (sixteenfold_vertex_near r u hu)).
Defined.

Definition sixteenfold_face_vertex p q (f : face p q) v
  (hv : sixteenfold_mesh_vertex p v) : sixteenfold_mesh_vertex q v.
Proof.
  intro i. pose (axis := component_face p q f i).
  exact (leq_trans (nat_mul_l_monotone 16 (fst axis)) (fst (hv i)),
    leq_trans (snd (hv i)) (nat_mul_l_monotone 16 (snd axis))).
Defined.

Definition relaxed_binary_sign_subface p q p' q' (fp : face p' p) (fq : face q' q) i b
  (s : quaternion_relaxed_binary_sign p q i b) : quaternion_relaxed_binary_sign p' q' i b :=
  fun v w hv hw => s v w (sixteenfold_face_vertex p' p fp v hv) (sixteenfold_face_vertex q' q fq w hw).

Definition relaxed_ternary_sign_subface p q r p' q' r'
  (fp : face p' p) (fq : face q' q) (fr : face r' r) i b
  (s : quaternion_relaxed_ternary_sign p q r i b) : quaternion_relaxed_ternary_sign p' q' r' i b :=
  fun v w u hv hw hu => s v w u (sixteenfold_face_vertex p' p fp v hv)
    (sixteenfold_face_vertex q' q fq w hw) (sixteenfold_face_vertex r' r fr u hu).

Print Assumptions quaternion_relaxed_binary_chart.
Print Assumptions quaternion_relaxed_ternary_chart.
