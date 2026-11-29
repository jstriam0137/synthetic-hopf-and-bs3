From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells SignedFlags Hemisphere.
Require OctahedralFrames RotationTorsors DiagonalCharts CapExplicitFlags ColoredCaps SignedChartCells.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module OctahedralCellCharts.
Local Notation axes := RotationTorsors.RotationTorsors.axes.
Local Notation signs := RotationTorsors.RotationTorsors.signs.
Section Octahedron.
Context `{Univalence} (T:RotationTorsors.RotationTorsors.base).
Local Notation P := (signed_axis_presentation (axes T) (signs T)).
Local Definition signs_finite (i:axes T) : Finite (signs T i).
Proof.
  pose proof (OctahedralFrames.OctahedralFrames.sign_chart T i) as e. strip_truncations.
  exact (finite_equiv' Bool e^-1%equiv DiagonalCharts.RotatingDiagonal.bool_finite).
Defined.
Definition rank_graph : IsTrunc 1 (FlagCells.flag_graph P) :=
  @SignedChartCells.SignedChartCells.rank_graph_groupoid _ _ (DiagonalCharts.RotatingDiagonal.finite_axes T)
    (signs T) signs_finite (@isconnected_pred 0 _ (OctahedralFrames.OctahedralFrames.sphere_connected T)).
Context {S:Type} `{IsHSet S} (hv:IsHSet (flag_vertex P))
 (lab:flag_vertex P->cap_label S)
 (edge:forall e,compatible (lab (flag_src P e)) (lab (flag_tgt P e)))
 (face:forall t,meets_cap (lab (flag_src P (flag_first P t))) (lab (flag_tgt P (flag_first P t)))
   (lab (flag_tgt P (flag_last P t)))).
Local Notation Kc := (ColoredCaps.ColoredCaps.sorted_cap P lab edge face).
Definition chart_cells (disks:forall s,Contr (flag_realization (Kc s))) :
 ColoredCaps.ColoredCaps.colored_chart P hv lab edge face disks ==
   CapExplicitFlags.CapExplicitFlags.colored P hv lab edge face disks :=
 SignedChartCells.SignedChartCells.colored_cells (signs T) rank_graph hv lab edge face disks.
End Octahedron.
End OctahedralCellCharts.
