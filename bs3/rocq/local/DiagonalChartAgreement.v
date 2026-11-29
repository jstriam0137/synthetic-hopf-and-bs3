From HoTT Require Import Basics Types.
Require DiagonalChartFromTriangles DiagonalPhysicalFaces.
Local Set Universe Minimization ToSet.
Module DiagonalChartAgreement.
Section Flag.
Polymorphic Universe u. Polymorphic Constraint Set < u.
Context `{Univalence}.
Let chart:=@DiagonalChartFromTriangles.DiagonalChartFromTriangles.comparison@{u} H.
Local Ltac domain f:=let ty:=type of f in lazymatch ty with forall _:?P,_=>exact P end.
Context (T:ltac:(domain chart))(i:ltac:(domain (chart T)))(d:ltac:(domain (chart T i))).
Local Opaque SortedPhysicalComparison.SortedPhysicalComparison.boundary_condition.
Definition comparison:=chart T i d (DiagonalPhysicalFaces.DiagonalPhysicalFaces.verified T i d).
End Flag.
End DiagonalChartAgreement.
