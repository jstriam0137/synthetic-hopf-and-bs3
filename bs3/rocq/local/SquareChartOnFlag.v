From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.WildCat Require Import Core Equiv Universe.
Require Import UniversalAxis PolarAssembly SignedChartAtNormal PolygonPolarChart ChartMonodromy.
Require SquarePolarAssembly OctahedralPolarCharts FlagNormalChart SquareFlagNormalization EquatorPermutations.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module SquareChartOnFlag.
Import OctahedralPolarCharts.OctahedralPolarCharts.
Section Flag.
Context `{Univalence} (T:R.base) (i:R.axes T) (d:M.diagonals T).
Local Notation V := (R.signs T i).
Local Notation Z := (polar_labels (SquarePolarAssembly.SquarePolarAssembly.Z T i)).
Local Notation j := (FlagNormalChart.FlagNormalChart.axis_flag_equator T i d).
Definition opposite_ray : V <~> V :=
  Build_Equiv _ _ (AxisPolygonPeriod.AxisPolygonPeriod.negate_sign T i)
    (isequiv_homotopic' (Bool.negb_baut_bool (two_signs V (W.sign_chart T i)))
      (EquatorPermutations.EquatorPermutations.sign_swap_value T i (W.sign_chart T i))).
Local Opaque SquareSemicircles.SquareSemicircles.signed_walk PolygonTourTransport.subdivided_walk
  EquatorSignChange.square_subdivision_reversal AxisCharts.RotatingChart.are_axes
  PolarCharts.PolarCharts.axis_chart FlagNormalChart.FlagNormalChart.axis_flag_equator.
Local Definition read_chart (c:polar_chart (W.sphere T) (W.reflection T)) := chart_to_plane c.
Local Definition frame_map_paths (c d:polar_chart (W.sphere T) (W.reflection T)) (p:c=d) :
  read_chart c == read_chart d := fun w=>ap (fun k=>chart_to_plane k w) p.

(** The independently descended D4 chart equals the normal-square chart,
    including the sign reversal on its transverse ray. The second
    component of this pair is the path of whole polar charts. *)
Definition coordinate_chart_on_flag :=
  ltac:(let c := eval cbv beta zeta iota delta [OctahedralPolarCharts.OctahedralPolarCharts.axial
    SquarePolarAssembly.SquarePolarAssembly.coordinate_polar_chart] in (axial T i) in
  lazymatch c with
  | @signed_tour_chart ?U ?labels ?angular ?space ?a ?r ?f ?h ?arc ?tour =>
    exact (@normalized_signed_chart U labels angular space a r f h arc tour j opposite_ray
      (SquareFlagNormalization.SquareFlagNormalization.south T i d)
      (SquareFlagNormalization.SquareFlagNormalization.halves T i d))
  end).
Definition coordinate_frame_projection := frame_map_paths _ _ coordinate_chart_on_flag.2.
End Flag.
End SquareChartOnFlag.
