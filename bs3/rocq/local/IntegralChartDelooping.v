From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces Require Import Spheres.
Require IntegralDegreeTests OrbitChartDelooping.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module IntegralChartDelooping.
Module C:=OrbitChartDelooping.OrbitChartDelooping.
Module I:=IntegralDegreeTests.IntegralDegreeTests.
Local Opaque C.S.agreement C.C.degree_tests.

Definition at_gluing `{Univalence} (a:C.S.agreement):
  {B:pType & prod (IsConnected (Tr 0) B) (loops B <~>* psphere 3)}:=
  C.delooping a (I.verified a).
End IntegralChartDelooping.
