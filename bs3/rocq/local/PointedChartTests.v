From HoTT Require Import Basics Types HSet Pointed Truncations Colimits.Pushout.
Require Import TorsorCoordinates WindingPushout.
Require DegreesAtCoordinates SmallUpperTests MarkedSpanConnectivity FlagSecondRestriction PolarOrbitInput.
Local Set Universe Minimization ToSet.
Module PointedChartTests.
Import PolarOrbitInput.PolarOrbitInput.
Local Notation base_connected:=MarkedBaseConnectivity.MarkedBaseConnectivity.flag_base_connected.
Local Notation axis_connected:=MarkedBaseConnectivity.MarkedBaseConnectivity.axis_base_connected.
Local Notation diagonal_connected:=MarkedBaseConnectivity.MarkedBaseConnectivity.diagonal_base_connected.
Local Opaque S.projection frame S.O.axial OrientedDiagonalChart.OrientedDiagonalChart.corrected_diagonal R.rotation_group R.axes M.diagonals S.W.sphere S.W.reflection S.W.frames_at.
Local Opaque LowerOrbitTests.LowerOrbitTests.group_coordinates SecondOrbitExactness.SecondOrbitExactness.exact_at SizedDegreeAssembly.SizedDegreeAssembly.test.
Section Geometry.
Context `{Univalence}(a:S.agreement).
Let coordinates:=chart a.
Local Definition start:=DegreesAtCoordinates.DegreesAtCoordinates.tests coordinates.
Local Definition three:=start SmallUpperTests.SmallUpperTests.null_three.
Local Definition upper:=three SmallUpperTests.SmallUpperTests.fourth.
Local Definition connected:=MarkedSpanConnectivity.MarkedSpanConnectivity.close AxialChartSquare.AxialChartSquare.frame_family R.axes M.diagonals upper
 fiber_connected base_connected axis_connected diagonal_connected winding_plane_connected (torsors_connected R.rotation_group).
Definition tests:=connected FlagSecondRestriction.FlagSecondRestriction.extends.
Definition fifth:=DegreesAtCoordinates.DegreesAtCoordinates.upper_five coordinates SmallUpperTests.SmallUpperTests.fifth.
End Geometry.
End PointedChartTests.
