From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq GraphQuotient.
From HoTT.Homotopy Require Import Join.
Require Import AxisCharts ChartMonodromy.
Require SquareSubdivisionAnchor OctahedralPolarCharts ExplicitSquareFamily.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitSquareAnchor.
Module A:=SquareSubdivisionAnchor.SquareSubdivisionAnchor.
Module F:=ExplicitSquareFamily.ExplicitSquareFamily.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Section Chart.
Context `{Univalence}(T:O.R.base)(i:O.R.axes T).
Local Existing Instance RotatingChart.are_axes.
Local Existing Instance RotatingChart.axes_decidable.
Let geom:=A.computation i (PolarCharts.PolarCharts.three T) (O.R.signs T) (O.W.sign_chart T).
Local Ltac parts k:=let alg:=eval cbv beta iota zeta delta [geom A.computation] in geom in
 lazymatch alg with @A.P.commutes ?u ?D ?I ?U ?S ?E ?f ?b ?q ?uq ?sq ?hc ?Z ?v ?an ?beta=>
 k u D I U S E b q uq sq hc Z v an end.
Let D:=ltac:(parts ltac:(fun u D I U S E b q uq sq hc Z v an=>exact D)).
Let Z:=ltac:(parts ltac:(fun u D I U S E b q uq sq hc Z v an=>exact Z)).
Let angular:=ltac:(parts ltac:(fun u D I U S E b q uq sq hc Z v an=>exact an)).
Definition node (t:D)(z:Z t):=ltac:(let at_vertex:=eval hnf in (angular t z) in
 lazymatch at_vertex with @gq _ _ ?v=>exact v | @coeq _ _ _ _ ?v=>exact v end).
Definition computation:=ltac:(parts ltac:(fun u D I U S E b q uq sq hc Z v an=>
 exact (@A.P.commutes u D I U S E (fun t=>F.cap T i t) b q uq sq hc Z v an
   (fun t z=>F.beta T i t (node t z))))).
End Chart.
End ExplicitSquareAnchor.
