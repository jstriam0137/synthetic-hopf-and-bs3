From HoTT Require Import Basics Types Pointed Truncations.
Require PointedChartTests RestrictedOrbitClasses.
Local Set Universe Minimization ToSet.
Module PolarDegreeTests.
Local Notation agreement:=SimpleConnectivityAtChart.SimpleConnectivityAtChart.agreement.
Section Geometry.
Context `{Univalence}(a:agreement).
Definition tests:=PointedChartTests.PointedChartTests.tests a (RestrictedOrbitClasses.RestrictedOrbitClasses.second a).
Definition fifth:=PointedChartTests.PointedChartTests.fifth a.
End Geometry.
End PolarDegreeTests.
