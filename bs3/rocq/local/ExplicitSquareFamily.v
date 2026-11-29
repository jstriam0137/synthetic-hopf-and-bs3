From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq GraphQuotient.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require Import SignedFlags AxisCharts ChartMonodromy PolygonPolarChart.
Require OctahedralPolarCharts EquivariantCaps ExplicitSignedCapModel SignedFamilyGraphs CapComparisonVertex ChangeCapFamily.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitSquareFamily.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Module G:=EquivariantCaps.EquivariantCaps.
Module M:=ExplicitSignedCapModel.ExplicitSignedCapModel.
Module V:=CapComparisonVertex.CapComparisonVertex.
Module A:=ChangeCapFamily.ChangeCapFamily.
Section Family.
Context `{Univalence}(T:O.R.base)(i:O.R.axes T).
Local Existing Instance RotatingChart.are_axes.
Local Existing Instance RotatingChart.axes_decidable.
Let I:Set:=O.R.axes T.
Let D:=I->BAut@{Set _} Bool.
Let L (z:D)(i:I):Set:=(z i).1.
Let X (z:D):Set:=signed_axis_sphere I (L z).
Let Y (z:D):Set:=Join (z i) (axis_equator (L z) i).
Definition original (z:D):X z<~>Y z:=G.chart i (PolarCharts.PolarCharts.three T) z.
Local Ltac parts z k:=let t:=eval cbv beta iota zeta delta [original G.chart PolarCharts.PolarCharts.axis_chart] in (original z) in M.extract t k.
Definition cap (z:D):X z<~>Y z.
Proof. parts z ltac:(fun post S hs P hv lab edge face disks=>
 exact (post oE M.E.colored P hv lab edge face disks)). Defined.
Definition compare (z:D):original z==cap z.
Proof. parts z ltac:(fun post S hs P hv lab edge face disks=>
 exact (M.agrees (L z) (SignedFamilyGraphs.SignedFamilyGraphs.rank_graph T z) hv lab edge face disks post)). Defined.
Definition beta (z:D)(v:Hemisphere.equator_nodes (axis_color (L z) i)):
 cap z (ColoredCaps.ColoredCaps.flag_point _ v.1)=joinr(gq v).
Proof. parts z ltac:(fun post S hs P hv lab edge face disks=>exact (V.on_polygon (L z) hv lab edge face v)). Defined.
Local Ltac chart k:=let t:=eval cbv beta iota zeta delta [O.axial SquarePolarAssembly.SquarePolarAssembly.coordinate_polar_chart] in (O.axial T i) in
 lazymatch t with @signed_tour_chart ?U ?Z ?C ?X ?a ?r ?f ?cm ?ar ?tour=>k U f cm ar tour end.
Definition replacement:=ltac:(chart ltac:(fun U f cm ar tour=>
 let m:=eval cbv beta iota zeta delta [G.axis_equivalence_antipode] in cm in
 lazymatch m with @polar_projection_commutes ?u ?D ?I ?labels ?poles ?E ?f ?b ?q ?uq ?sq ?h=>
 exact (@A.same u D I labels poles E b q uq sq h ar tour original cap compare) end)).
End Family.
End ExplicitSquareFamily.
