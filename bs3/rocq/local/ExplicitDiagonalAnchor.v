From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq GraphQuotient.
From HoTT.Homotopy Require Import Join.
Require Import AxisCharts ChartMonodromy.
Require SmallHexagonAnchor ExplicitDiagonalFamily.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitDiagonalAnchor.
Module A:=SmallHexagonAnchor.SmallHexagonAnchor.
Module F:=ExplicitDiagonalFamily.ExplicitDiagonalFamily.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Section Chart.
Context `{Univalence}(T:O.R.base)(d:O.M.diagonals T).
Let geom:=A.computation T d.
Local Ltac parts k:=let alg:=eval cbv beta iota zeta delta [geom A.computation] in geom in
 lazymatch alg with @A.P.commutes ?u ?D ?I ?U ?S ?E ?f ?b ?q ?uq ?sq ?hc ?Z ?v ?an ?beta=>
 k u D I U S E b q uq sq hc Z v an end.
Let D:=ltac:(parts ltac:(fun u D I U S E b q uq sq hc Z v an=>exact D)).
Let Z:=ltac:(parts ltac:(fun u D I U S E b q uq sq hc Z v an=>exact Z)).
Let angular:=ltac:(parts ltac:(fun u D I U S E b q uq sq hc Z v an=>exact an)).
Definition node (t:D)(z:Z t):=ltac:(let at_vertex:=eval hnf in (angular t z) in
 lazymatch at_vertex with @gq _ _ ?v=>exact v | @coeq _ _ _ _ ?v=>exact v end).
Definition computation:=ltac:(parts ltac:(fun u D I U S E b q uq sq hc Z v an=>
 exact (@A.P.commutes u D I U S E (fun t=>F.cap T t) b q uq sq hc Z v an
   (fun t z=>F.beta T t (node t z))))).
End Chart.
End ExplicitDiagonalAnchor.
