From HoTT Require Import Basics Types Truncations.
Require Import PolarAssembly SignedChartAtNormal PolygonPolarChart.
Require HexagonPolarAssembly OctahedralPolarCharts HexagonFlagNormalization.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module HexagonChartOnFlag.
Import OctahedralPolarCharts.OctahedralPolarCharts.
Section Flag.
Context `{Univalence} (T:R.base) (i:R.axes T) (d:M.diagonals T).
Local Notation j := (HexagonFlagNormalization.HexagonFlagNormalization.diagonal_flag_equator T i d).
Local Notation perm := (FlagHexagonGeometry.FlagHexagonGeometry.opposite_pole T d).
Local Opaque PolygonTourTransport.subdivided_walk HexagonSemicircles.HexagonSemicircles.signed_walk
  HexagonMonodromy.HexagonMonodromy.q HexagonFlagNormalization.HexagonFlagNormalization.diagonal_flag_equator
  DiagonalPolarMonodromy.DiagonalPolarMonodromy.sphere_equivalence.
Local Definition projection_paths (c b:polar_chart (W.sphere T) (W.reflection T)) (p:c=b) :
  chart_to_plane c == chart_to_plane b := fun z=>ap (fun v=>chart_to_plane v z) p.

(** With the minority sign as the label of the intermediate face,
    the normalized chart uses the opposite signed ray. *)
Definition diagonal_chart_on_flag :=
  ltac:(let c := eval cbv beta zeta iota delta [OctahedralPolarCharts.OctahedralPolarCharts.diagonal
    HexagonPolarAssembly.HexagonPolarAssembly.diagonal_polar_chart] in (diagonal T d) in
  lazymatch c with
  | @signed_tour_chart ?U ?labels ?angular ?space ?a ?r ?f ?h ?arc ?tour =>
    exact (@normalized_signed_chart U labels angular space a r f h arc tour j perm
      (HexagonFlagNormalization.HexagonFlagNormalization.south T i d)
      (HexagonFlagNormalization.HexagonFlagNormalization.halves T i d))
  end).
Definition diagonal_frame_projection := projection_paths _ _ diagonal_chart_on_flag.2.
End Flag.
End HexagonChartOnFlag.
