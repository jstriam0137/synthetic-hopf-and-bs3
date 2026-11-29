From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import TruncType BAut.
From HoTT.Spaces.BAut Require Import Bool.
Require RotationTorsors OctahedralOrbits OctahedralFrames EquivariantCaps FlagNormalChart FlagNormalReversal PolarCharts FlagFrameIsotopy.
Require Import ProjectivePlane UniversalAxis SpinAxis AxisCharts ChartMonodromy.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module FlagPolarComparison.
Module R := RotationTorsors.RotationTorsors.
Module M := OctahedralOrbits.OctahedralOrbits.
Module W := OctahedralFrames.OctahedralFrames.
Module C := EquivariantCaps.EquivariantCaps.
Module P := PolarCharts.PolarCharts.

Definition sign_pair `{Univalence} (T:R.base) (i:R.axes T) : two_point_sets.
Proof.
  exists (Build_HSet (R.signs T i)).
  refine (Trunc_functor (-1) _ (W.sign_chart T i)).
  exact (equiv_path_trunctype (Build_HSet (R.signs T i)) (Build_HSet Bool)).
Defined.

Section Comparison.
  Context `{Univalence} (T:R.base) (i:R.axes T) (d:M.diagonals T).
  Local Notation V := (R.signs T i).
  Local Notation l := (R.signs T).
  Local Notation h := (W.sign_chart T).
  Local Notation Z := (sign_pair T i).
  Local Notation n := (signs_swap (two_signs V (h i))).
  Local Existing Instance AxisCharts.RotatingChart.axes_decidable.

  Local Definition cap := @C.axis_equivalence _ (R.axes T) (AxisCharts.RotatingChart.are_axes T) _
    i (P.three T) l h.
  Local Definition eq_circle := FlagNormalChart.FlagNormalChart.axis_flag_equator T i d.
  Definition signed_normal_sphere : W.sphere T <~> FlagFrameIsotopy.flag_normal_sphere Z :=
    equiv_trijoin_twist V Bool V oE equiv_functor_join equiv_idmap eq_circle^-1 oE cap.

  Local Definition same_swap : forall s:V, n s = polar_swap Z s.
  Proof.
    pose (p := path_ishprop (two_signs V (h i)).2 (polar_signs Z).2).
    exact (ap10_equiv (ap (fun w => (negb_baut_bool (V;w) : V <~> V)) p)).
  Defined.

  Definition signed_normal_reversal :
    signed_normal_sphere o W.reflection T ==
    FlagFrameIsotopy.common_normal_antipode Z o signed_normal_sphere.
  Proof.
    intro x. pose (u := cap x). pose (J := equiv_trijoin_twist V Bool V).
    pose (A := functor_join (idmap : V -> V) eq_circle^-1).
    refine (ap (J o A) (@C.axis_equivalence_antipode _ _ (AxisCharts.RotatingChart.are_axes T) _
      i (P.three T) l h x) @ _).
    refine (ap J ((functor_join_compose n (coordinate_equator_flip i l h) idmap eq_circle^-1 u)^ @ _) @ _).
    - refine (functor2_join (fun _ => 1) (FlagNormalReversal.FlagNormalReversal.axial_reversal_inverse T i d) u @ _).
      exact (functor_join_compose (idmap : V->V) eq_circle^-1 n (functor_join negb n) u).
    - refine (trijoin_twist_nat n negb n (A u) @ _).
      exact (functor2_join (fun _ => 1) (fun y => functor2_join same_swap same_swap y) (J (A u))).
  Defined.

  Definition normal_frame_equivalence : W.frames_at T <~> axis_frames (FlagFrameIsotopy.common_normal_antipode Z) :=
    FlagFrameIsotopy.chart_frame_equiv signed_normal_sphere (fun x => ap tr (signed_normal_reversal x)).
  Definition flagged_coordinate_projection := FlagFrameIsotopy.common_corner_projection Z o normal_frame_equivalence.
  Definition flagged_diagonal_projection := FlagFrameIsotopy.common_transverse_projection Z o normal_frame_equivalence.
  Definition flagged_projection_isotopy : flagged_coordinate_projection == flagged_diagonal_projection :=
    fun w => FlagFrameIsotopy.common_flag_projection_isotopy Z (normal_frame_equivalence w).
End Comparison.
End FlagPolarComparison.

