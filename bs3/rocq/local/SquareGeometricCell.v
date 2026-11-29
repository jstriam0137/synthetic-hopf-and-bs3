From HoTT Require Import Basics Types.
Require SquareExplicitNormals SquareNormalGauges MarkedCellEdge.
Local Set Universe Minimization ToSet.
Module SquareGeometricCell.
Local Notation explicit:=SquareExplicitNormals.SquareExplicitNormals.cell.
Local Notation cell:=ExplicitVertexCoordinates.ExplicitVertexCoordinates.cell.
Local Notation changes:=MarkedCellEdge.MarkedCellEdge.same.
Local Notation labels:=SquareSharedCode.SquareSharedCode.labels.
Section Flag.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)
 (d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Local Ltac parts k:=
 let raw:=eval cbv beta iota zeta delta [explicit] in (explicit T i d) in
 lazymatch raw with @cell ?u ?I ?S ?A ?hs ?L ?hv ?lab ?ed ?fc ?j ?v ?n ?located ?ang=>
 let tags:=eval cbv beta iota zeta delta [labels] in (labels T i d hv) in
 lazymatch tags with @CapSectorCode.CapSectorCode.labels _ _ _ _ _ ?ht _ _ _ ?edge _ _ _ _ _ _ _ _ _ _ _=>
 k u I S A hs L hv lab ed fc j v n located ang ht edge end end.
Definition geometric:=ltac:(parts ltac:(fun u I S A hs L hv lab ed fc j v n located ang ht edge=>
 exact (@cell u I S A ht L hv lab edge fc j v n located ang))).
Definition same:=ltac:(parts ltac:(fun u I S A hs L hv lab ed fc j v n located ang ht edge=>
 exact (@changes u I S A L lab ed edge fc j v n located ang hs ht hv hv))).
End Flag.
End SquareGeometricCell.
