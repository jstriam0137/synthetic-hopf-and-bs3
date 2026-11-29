From HoTT Require Import Basics Types.
Require ExplicitDiagonalAnchor HexagonSubdivisionRays.
Local Set Universe Minimization ToSet.
Module ExplicitDiagonalRays.
Local Notation computation:=ExplicitDiagonalAnchor.ExplicitDiagonalAnchor.computation.
Local Notation commutes:=PolarCapAnchor.PolarCapAnchor.commutes.
Section Geometry.
Context `{Univalence}(T:RotationTorsors.RotationTorsors.base)(i:RotationTorsors.RotationTorsors.axes T)(d:OctahedralOrbits.OctahedralOrbits.diagonals T).
Let geometry:=computation T d.
Local Ltac with_cap k:=
 let h:=eval cbv beta iota zeta delta [geometry computation] in geometry in
 lazymatch h with @commutes ?u ?D ?I ?U ?S ?E ?cap ?b ?move ?hm ?hs ?hc ?Z ?v ?angle ?beta=>
 k (cap b) (beta b) end.
Definition north:=ltac:(with_cap ltac:(fun cap beta=>exact (HexagonSubdivisionRays.HexagonSubdivisionRays.north T i d cap beta))).
Definition south:=ltac:(with_cap ltac:(fun cap beta=>exact (HexagonSubdivisionRays.HexagonSubdivisionRays.southern T i d cap beta))).
End Geometry.
End ExplicitDiagonalRays.
