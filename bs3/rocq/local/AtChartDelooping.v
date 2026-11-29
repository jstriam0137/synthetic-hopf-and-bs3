From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
Require Import ProjectivePlane PolarAssembly.
Require SimpleConnectivityAtChart MarkedPlaneDelooping.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module AtChartDelooping.
Module S:=SimpleConnectivityAtChart.SimpleConnectivityAtChart.
Module P:=S.P.
Module W:=S.W.
Module M:=S.M.
Module D:=MarkedPlaneDelooping.MarkedPlaneDelooping.
Local Notation diagonal:=OrientedDiagonalChart.OrientedDiagonalChart.corrected_diagonal.
Local Opaque S.O.axial diagonal W.sphere W.frames_at W.reflection
  W.R.rotation_group W.R.axes M.diagonals.

(** Both restrictions of the corrected projection are maps of the
    universal polar frame bundle. *)
Section Chart.
Context `{Univalence} (a:S.agreement).
Local Definition diagonal_bound:=P.marking_truncated M.diagonals M.diagonals_set diagonal.
Local Opaque P.marking_to_plane UniversalAxis.polar_frame_plane chart_on_frames.
Definition from_contraction:=
  D.polarized S.O.axial (P.marking_to_plane M.diagonals diagonal) diagonal_bound a.
End Chart.
End AtChartDelooping.
