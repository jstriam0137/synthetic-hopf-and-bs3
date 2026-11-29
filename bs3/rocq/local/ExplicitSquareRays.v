From HoTT Require Import Basics Types.
Require ExplicitSquareAnchor SquareSubdivisionRays.
Local Set Universe Minimization ToSet.
Module ExplicitSquareRays.
Module A:=ExplicitSquareAnchor.ExplicitSquareAnchor.
Module P:=SquareSubdivisionRays.SquareSubdivisionRays.
Section Geometry.
Context `{Univalence}(T:A.O.R.base)(i:A.O.R.axes T)(d:A.O.M.diagonals T).
Let geometry:=A.computation T i.
Local Ltac with_cap k:=
 let h:=eval cbv beta iota zeta delta [geometry A.computation] in geometry in
 lazymatch h with @A.A.P.commutes ?u ?D ?I ?U ?S ?E ?cap ?b ?move ?hm ?hs ?hc ?Z ?v ?angle ?beta=>
 k (cap b) (beta b) end.
Definition north:=ltac:(with_cap ltac:(fun cap beta=>exact (P.northern T i d cap beta))).
Definition south:=ltac:(with_cap ltac:(fun cap beta=>exact (P.southern T i d cap beta))).
End Geometry.
End ExplicitSquareRays.
