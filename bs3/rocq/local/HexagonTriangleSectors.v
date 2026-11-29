From HoTT Require Import Basics Types Truncations.
Require Import FlagCells SignedFlags EquatorPolygon.
Require HexagonCapSectors HexagonCompressionPaths HexagonCompression HexagonFlagNormalization.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonTriangleSectors.
Local Notation Rb := FlagNormalChart.FlagNormalChart.R.base.
Local Notation axes := FlagNormalChart.FlagNormalChart.R.axes.
Local Notation signs := FlagNormalChart.FlagNormalChart.R.signs.
Local Notation diags := FlagNormalChart.FlagNormalChart.M.diagonals.
Section Flag.
Context `{Univalence}(T:Rb)(i:axes T)(d:diags T).
Local Notation L := (signs T).
Local Notation b := (HexagonMonodromy.HexagonMonodromy.b T d).
Local Notation j := (HexagonFlagNormalization.HexagonFlagNormalization.flagged_equator T i d).
Local Definition hsign := ltac:(let c:=eval cbv beta delta [HexagonMonodromy.HexagonMonodromy.sub] in (HexagonMonodromy.HexagonMonodromy.sub T b) in
 lazymatch c with @diagonal_equator_subdivision _ _ _ _ _ _ _ _ ?h _=>exact h end).
Local Notation ad := (HexagonCompression.HexagonCompression.axis_dec T).
Local Notation identify := (fun x=>HexagonCompression.HexagonCompression.corner_dec T d x (FlagHexagonJoin.FlagHexagonJoin.shared_corner T i d)).
Local Notation arc := (HexagonCompression.HexagonCompression.dart T i d).
Local Notation compare := (HexagonCompressionPaths.HexagonCompressionPaths.inverse_subdivision T i d).
Local Opaque HexagonFlagNormalization.HexagonFlagNormalization.flagged_equator HexagonCompression.HexagonCompression.corner_dec HexagonCompression.HexagonCompression.axis_dec.
Definition closed_face := HexagonCapSectors.HexagonCapSectors.closed_face T i d hsign ad identify arc j^-1 compare.
End Flag.
End HexagonTriangleSectors.
