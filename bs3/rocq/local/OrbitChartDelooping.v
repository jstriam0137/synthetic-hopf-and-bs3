From HoTT Require Import Basics Types Pointed Truncations Colimits.Pushout.
From HoTT.Spaces Require Import Spheres.
Require AtChartDelooping DeloopingFromOrbitCohomology.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module OrbitChartDelooping.
Module A:=AtChartDelooping.AtChartDelooping.
Module C:=DeloopingFromOrbitCohomology.DeloopingFromOrbitCohomology.
Module S:=A.S.
Local Opaque S.O.axial OrientedDiagonalChart.OrientedDiagonalChart.corrected_diagonal
  S.W.sphere S.W.frames_at S.W.reflection S.O.R.rotation_group S.O.R.axes S.M.diagonals.

(** The cohomology tests contract the orbit pushout for the same projection
    whose two restrictions are 1-truncated. Its 2-connected cover diagram
    then supplies the required pointed loop equivalence. *)
Definition delooping `{Univalence} (a:S.agreement)(tests:C.degree_tests a):
  {B:pType & prod (IsConnected (Tr 0) B) (loops B <~>* psphere 3)} :=
  A.from_contraction a (C.orbit_contraction a tests).
End OrbitChartDelooping.
