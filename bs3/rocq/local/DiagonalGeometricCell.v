From HoTT Require Import Basics Types.
Require DiagonalExplicitNormals HexagonTriangleSectors HexagonSharedCode MarkedCellEdge.
Local Set Universe Minimization ToSet.
Module DiagonalGeometricCell.
Local Notation explicit:=DiagonalExplicitNormals.DiagonalExplicitNormals.mixed_cell.
Local Notation cell:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.cell.
Local Notation changes:=MarkedCellEdge.MarkedCellEdge.same.
Local Notation labels:=HexagonSharedCode.HexagonSharedCode.labels.
Local Notation closed:=HexagonTriangleSectors.HexagonTriangleSectors.closed_face.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Opaque HexagonMonodromy.HexagonMonodromy.b HexagonMonodromy.HexagonMonodromy.sub
 RotationTorsors.RotationTorsors.axes OctahedralOrbits.OctahedralOrbits.diagonals
 DiagonalCharts.RotatingDiagonal.axes_inhabited DiagonalCharts.RotatingDiagonal.others_exist
 DiagonalCharts.diagonal_color.
Local Ltac parts k:=
 let raw:=eval cbv beta iota zeta delta [explicit] in (explicit T i d) in
 lazymatch raw with @cell ?u ?I ?S ?A ?hs ?L ?hv ?lab ?ed ?fc ?j ?v ?n ?located ?ang=>
 let c:=eval cbv beta iota zeta delta [closed] in (closed T i d) in
 lazymatch c with @HexagonCapSectors.HexagonCapSectors.closed_face _ _ _ _ ?set ?ad ?ident ?inc ?read ?agree=>
 let tags:=eval cbv beta iota zeta delta [labels] in (labels T i d set ad ident inc read agree hv) in
 lazymatch tags with @CapSectorCode.CapSectorCode.labels _ _ _ _ _ ?ht _ _ _ ?edge _ _ _ _ _ _ _ _ _ _ _=>
 k u I S A hs L hv lab ed fc j v n located ang ht edge end end end.
Definition geometric:=ltac:(parts ltac:(fun u I S A hs L hv lab ed fc j v n located ang ht edge=>
 exact (@cell u I S A ht L hv lab edge fc j v n located ang))).
Definition same:=ltac:(parts ltac:(fun u I S A hs L hv lab ed fc j v n located ang ht edge=>
 exact (@changes u I S A L lab ed edge fc j v n located ang hs ht hv hv))).
End Flag.
End DiagonalGeometricCell.
