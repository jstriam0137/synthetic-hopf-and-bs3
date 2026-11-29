From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require Import AxisCharts SignedFlags.
Require SmallHexagonAnchor HexagonSourceAtChart HexagonFlagNormalization PolygonNormalEndpointPaths SubdivisionFlagRays.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module HexagonSubdivisionRays.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)(d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Let between:=HexagonSourceAtChart.HexagonSourceAtChart.between T i d.
Let z:=ltac:(let t:=type of between in lazymatch t with (_ @ ?step) @ _ = _=>
 lazymatch step with ?f ?w=>exact w end end).
Let sq:=SmallHexagonAnchor.SmallHexagonAnchor.computation T d z.
Local Ltac parts k:=let g:=eval cbv beta iota zeta delta [sq SmallHexagonAnchor.SmallHexagonAnchor.computation] in sq in
 lazymatch g with @PolarCapAnchor.PolarCapAnchor.commutes ?u ?D ?I ?U ?S ?E ?f ?d0 ?q ?uq ?sq ?hc ?Z ?v ?an ?beta ?z=>
 k I U S E d0 q hc Z v an z end.
Let Z:=ltac:(parts ltac:(fun I U S E d0 q hc Z v an z=>exact (Z d0))).
Let vertex(w:Z):=ltac:(parts ltac:(fun I U S E d0 q hc Z v an z=>
 let t:=eval cbv beta zeta in (v d0 w) in lazymatch t with ColoredCaps.ColoredCaps.flag_point _ ?x=>exact x end)).
Let angle:=ltac:(parts ltac:(fun I U S E d0 q hc Z v an z=>exact (an d0))).
Let moved:=ltac:(parts ltac:(fun I U S E d0 q hc Z v an z=>exact (transport Z q z))).
Let q:=ltac:(let t:=type of sq in lazymatch t with _ = _ @ ap _ ?q=>exact q end).
Let I:Set:=RotationTorsors.RotationTorsors.axes T.
Let L:I->Set:=RotationTorsors.RotationTorsors.signs T.
Let draw:=MarkedAntipode.MarkedAntipode.draw@{Set Set} L.
Local Notation j:=(HexagonFlagNormalization.HexagonFlagNormalization.diagonal_flag_equator T i d).
Local Notation anti:=(HexagonMonodromy.HexagonMonodromy.equator_reversal T d).
Local Notation normal:=(SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d).
Local Notation pole:= (DiagonalCharts.RotatingDiagonal.poles T d).
Local Notation equator:= (DiagonalCharts.RotatingDiagonal.equatorial_polygon T d).
Context (cap:signed_axis_sphere@{Set Set Set Set Set} I L->Join pole equator)(beta:forall w:Z,cap(draw(vertex w))=joinr(angle w)).
Let hv:=@PolarCharts.PolarCharts.vertex_set _ I (OctahedralOrbits.OctahedralOrbits.axes_set T) L
 (fun k=>trunc_el_baut(ChartMonodromy.two_signs (L k) (OctahedralFrames.OctahedralFrames.sign_chart T k))).
Definition north:=SubdivisionFlagRays.SubdivisionFlagRays.north vertex draw angle cap beta j normal z (HexagonSourceAtChart.HexagonSourceAtChart.north T i d) 1.
Definition southern:=SubdivisionFlagRays.SubdivisionFlagRays.south hv vertex draw angle cap beta j normal z moved moved
 1 (HexagonSourceAtChart.HexagonSourceAtChart.south T i d) (HexagonSourceAtChart.HexagonSourceAtChart.south T i d) anti q 1 (HexagonFlagNormalization.HexagonFlagNormalization.south T i d) 1
 (PolygonNormalEndpointPaths.PolygonNormalEndpointPaths.diagonal_gauge T i d).
End Flag.
End HexagonSubdivisionRays.
