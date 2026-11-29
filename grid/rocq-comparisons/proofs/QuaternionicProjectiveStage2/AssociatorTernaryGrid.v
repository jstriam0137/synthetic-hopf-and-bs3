(** The common ternary sign certificate on the actual radius-64
    quaternionic grid.  It works with the existing eight-coordinate
    padding and proves the same coordinate sign for both polynomial
    bracketings on every vertex of a product of three source cells. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Int.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.Cells Geometry.GridBoxes Geometry.GridCharts
  Cochains.RegionCovers Geometry.GridBlocks Geometry.PinnedRectangles
  Geometry.PinnedCharts Geometry.ActiveGrid Geometry.ActiveSigns
  Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra.
Require Import QuaternionicAssociativity.FiniteQuaternionCoordinates.
Require Import QuaternionicProjectiveStage2.AssociatorFineChart.
Require Import QuaternionicProjectiveStage2.AssociatorDirectionalBounds.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Local Open Scope nat_scope.

Local Notation R := integer_ring.
Local Notation O8 := (octonion R).
Local Notation op := (oct_product R).
Local Notation qm := (qproduct R).
Local Notation quaternion_box := (pattern_box 127 8 (active_input_pattern 3)).

Definition quaternion_grid_axis (i : QuaternionAxis) : Axis :=
  match i with Q0 => R0 | Q1 => R1 | Q2 => R2 | Q3 => R3 end.

Lemma quaternion_fst_coordinate (x : O8) i :
  quaternion_coordinate (fst x) i = coord x (quaternion_grid_axis i).
Proof. destruct i; reflexivity. Qed.

Definition quaternion_mesh_cube p (hp : in_box 8 p quaternion_box)
  v (hv : mesh_vertex p v) : quaternion_cube 64 (fst (vertex_oct v)).
Proof.
  intro i. rewrite quaternion_fst_coordinate.
  exact (vertex_in_cube p (active_mesh_range 3 p hp) v hv (quaternion_grid_axis i)).
Defined.

Definition quaternion_mesh_near p v (hv : mesh_vertex p v) :
  quaternion_near 1 (fst (vertex_oct (lower_corner p))) (fst (vertex_oct v)).
Proof.
  intro i. rewrite 2 quaternion_fst_coordinate.
  exact (vertex_adjacent p v hv (quaternion_grid_axis i)).
Defined.

Definition quaternion_mesh_wall p (hp : in_box 8 p quaternion_box)
  (wall : pattern_flank 127 8 (active_input_pattern 3) p) :
  {i : QuaternionAxis & 64 <= magnitude (quaternion_coordinate
    (fst (vertex_oct (lower_corner p))) i)}.
Proof.
  destruct (wall_coordinate p (active_mesh_wall 3 p (active_mesh_range 3 p hp) wall))
    as [i bound].
  pose (support := cell_corner_support QuaternionAlgebra p hp).
  destruct i.
  - exact (Q0;bound).
  - exact (Q1;bound).
  - exact (Q2;bound).
  - exact (Q3;bound).
  - rewrite (support R4 idpath) in bound.
    exact (Empty_rec (not_lt_zero_r 63 bound)).
  - rewrite (support R5 idpath) in bound.
    exact (Empty_rec (not_lt_zero_r 63 bound)).
  - rewrite (support R6 idpath) in bound.
    exact (Empty_rec (not_lt_zero_r 63 bound)).
  - rewrite (support R7 idpath) in bound.
    exact (Empty_rec (not_lt_zero_r 63 bound)).
Defined.

Lemma supported_quaternion_product_fst (x y : O8)
  (sx : supported_coordinates QuaternionAlgebra x)
  (sy : supported_coordinates QuaternionAlgebra y) :
  fst (op x y) = qm (fst x) (fst y).
Proof.
  rewrite <- (quaternion_support_embedding x sx), <- (quaternion_support_embedding y sy).
  rewrite quaternion_embedding_product. reflexivity.
Qed.

Theorem quaternion_ternary_grid_chart (p q r : grid_cell 8)
  (hp : in_box 8 p quaternion_box) (hq : in_box 8 q quaternion_box)
  (hr : in_box 8 r quaternion_box)
  (wp : pattern_flank 127 8 (active_input_pattern 3) p)
  (wq : pattern_flank 127 8 (active_input_pattern 3) q)
  (wr : pattern_flank 127 8 (active_input_pattern 3) r) :
  {i : Axis & {b : Bool & ((algebra_axis QuaternionAlgebra i = FreeAxis) *
    (ternary_cell_sign (fun x y z => op (op x y) z) p q r i b *
     ternary_cell_sign (fun x y z => op x (op y z)) p q r i b))%type}}.
Proof.
  destruct (quaternion_mesh_wall p hp wp) as [ix bx].
  destruct (quaternion_mesh_wall q hq wq) as [iy by_].
  destruct (quaternion_mesh_wall r hr wr) as [iz bz].
  destruct (quaternion_ternary_signed_chart64
    (fst (vertex_oct (lower_corner p)))
    (fst (vertex_oct (lower_corner q)))
    (fst (vertex_oct (lower_corner r))) ix iy iz
    (quaternion_mesh_cube q hq _ (lower_is_vertex q))
    (quaternion_mesh_cube r hr _ (lower_is_vertex r)) bx by_ bz) as [i [b good]].
  exists (quaternion_grid_axis i), b. split.
  - destruct i; reflexivity.
  - assert (left_sign : ternary_cell_sign (fun x y z => op (op x y) z)
      p q r (quaternion_grid_axis i) b).
    { intros v w u hv hw hu.
      pose (sx := quaternion_mesh_vertex_support p hp v hv).
      pose (sy := quaternion_mesh_vertex_support q hq w hw).
      pose (sz := quaternion_mesh_vertex_support r hr u hu).
      rewrite <- quaternion_fst_coordinate.
      rewrite (supported_quaternion_product_fst _ _
        (supported_product QuaternionAlgebra _ _ sx sy) sz),
        (supported_quaternion_product_fst _ _ sx sy).
      exact (good (fst (vertex_oct v)) (fst (vertex_oct w)) (fst (vertex_oct u))
        (quaternion_mesh_cube p hp v hv) (quaternion_mesh_cube q hq w hw)
        (quaternion_mesh_near p v hv) (quaternion_mesh_near q w hw)
        (quaternion_mesh_near r u hu)). }
    split; [exact left_sign|].
    exact (snd (ternary_quaternion_cell_sign p q r hp hq hr (quaternion_grid_axis i) b)
      left_sign).
Defined.

Print Assumptions quaternion_ternary_grid_chart.
