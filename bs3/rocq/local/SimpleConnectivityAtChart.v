From HoTT Require Import Basics Types Truncations Colimits.Pushout.
Require Import PolarAssembly ProjectivePlane.
Require OctahedralPolarCharts OrientedDiagonalChart ConcretePolarConnectivity.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SimpleConnectivityAtChart.
Module P:=PolarAssembly.PolarAssembly.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Module M:=O.M.
Module W:=O.W.
Local Notation right_chart:=OrientedDiagonalChart.OrientedDiagonalChart.corrected_diagonal.
Local Opaque O.axial right_chart O.R.rotation_group O.R.axes M.diagonals W.sphere W.reflection W.frames_at.
Section Geometry.
Context `{Univalence}.
Definition connected:=ConcretePolarConnectivity.ConcretePolarConnectivity.pushout_simply_connected
 (P.marking_to_plane M.diagonals right_chart).
Local Ltac get_domain f:=let t:=type of f in lazymatch t with forall x:?D, _=>exact D end.
Definition agreement:Type:=ltac:(get_domain connected).
Context (a:agreement).
Let sc:=connected a.
Local Ltac get_projection f:=let t:=type of f in lazymatch t with
 IsConnected _ (@Pushout _ _ _ ?l ?r) => exact l end.
Definition projection:=ltac:(get_projection sc).
End Geometry.
End SimpleConnectivityAtChart.
