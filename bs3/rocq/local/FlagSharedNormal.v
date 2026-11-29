Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq GraphQuotient.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces.Finite Require Import Fin Finite.
From HoTT.Universes Require Import BAut TruncType.
Require Import SignedFlags AxisCharts DiagonalCharts EquatorPolygon UniversalAxis ProjectivePlane.
Require FlagNormal FlagNormalChart FlagIncidence.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module FlagSharedNormal.
Module D := RotatingDiagonal.
Module F := FlagIncidence.FlagIncidence.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module OA := OctahedralAction.OctahedralAction.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Definition choose_face (d:M.diagonal) (v:OA.vertex) (k:OA.axis) :
  D.choose d (F.on_face d v k)=D.choose d v.
Proof.
  apply BinaryOctahedral.BinaryOctahedral.eqb_sound. OA.enumerate_by (BinaryOctahedral.BinaryOctahedral.all_fin_sound 3) k. OA.each_vertex v.
  OA.enumerate_by M.all_diag_sound d. reflexivity.
Qed.

Section Normal.
Context `{Univalence} (T:R.base) (i:R.axes T) (d:M.diagonals T).
Local Notation L := (R.signs T).
Local Notation V := (L i).
Local Notation P := (D.poles T d).
Local Notation normal := (FlagNormal.FlagNormal.normal_sign T i d).
Local Notation idx := (FlagNormalChart.FlagNormalChart.normal_other_labels T i d).
Local Notation side := (D.side_at T d).
Local Notation poles := (D.orientation_at_vertex T d i).
Local Existing Instance D.finite_axes.
Local Existing Instance D.finite_poles.
Local Definition normal_label (j:other_axis (R.axes T) i) : poles (idx j) = side j.1 (normal j).
Proof.
  apply path_sigma_hprop, path_sigma_hprop, path_forall. intro t.
  apply choose_face.
Defined.
Definition normal_is_mixed :
  DiagonalCharts.edge_color (D.others_exist T) L side i normal = inr tt.
Proof.
  unfold DiagonalCharts.edge_color, consensus. destruct DiagonalCharts.test as [[u e]|n].
  2: reflexivity. exfalso.
  pose proof (OctahedralFrames.OctahedralFrames.sign_chart T i) as two. strip_truncations.
  pose (read := two oE poles^-1).
  assert (f : forall b:Bool, b=read u).
  { intro b. pose (j := idx^-1 (two^-1 b)).
    exact ((eisretr two b)^ @ ap two (eisretr idx (two^-1 b))^ @
      (ap two (eissect poles (idx j)))^ @ ap read (normal_label j @ e j)). }
  exact (true_ne_false (f true @ (f false)^)).
Defined.
Definition diagonal_normal : D.equatorial_polygon T d :=
  diagonal_equator_subdivision (D.axes_inhabited T) (D.others_exist T) L side
    (coeq (inl ((i;normal);normal_is_mixed))).
Definition coordinate_normal : RotatingChart.equator T i :=
  FlagNormalChart.FlagNormalChart.axis_flag_equator T i d (joinl true).

(** The common edge midpoint fixes the comparison of polar bases and
    fixes its transport on the angular coordinate. *)
Local Definition align {A B:two_point_sets} (p:A=B)
  {k:polar_coeff A} {l:polar_coeff B} (x:polar_circle (A;k)) (y:polar_circle (B;l)) :
  {q:(A;k)=(B;l) :> polar_base & transport polar_circle q x=y}.
Proof. destruct p. unfold polar_circle in x,y. cbn in x,y. destruct x,y. exact (1;1). Defined.
Definition align_charts (A B:two_point_sets) (a:A.1 <~> V) (b:B.1 <~> P)
  (k:polar_coeff A) (l:polar_coeff B)
  (ca:RotatingChart.equator T i -> polar_circle (A;k))
  (cd:D.equatorial_polygon T d -> polar_circle (B;l)) :
  {q:(A;k)=(B;l) :> polar_base & transport polar_circle q (ca coordinate_normal)=cd diagonal_normal}.
Proof.
  refine (align _ _ _). apply path_sigma_hprop, equiv_path_trunctype.
  exact (b^-1 oE poles oE a).
Defined.
End Normal.
End FlagSharedNormal.
