From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq GraphQuotient.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require Import SignedFlags DiagonalCharts ChartMonodromy PolygonPolarChart Hemisphere.
Require OctahedralPolarCharts DiagonalPolarMonodromy ExplicitSignedCapModel SignedFamilyGraphs CapComparisonVertex ChangeCapFamily.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitDiagonalFamily.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Module G:=DiagonalPolarMonodromy.DiagonalPolarMonodromy.
Module M:=ExplicitSignedCapModel.ExplicitSignedCapModel.
Module V:=CapComparisonVertex.CapComparisonVertex.
Module A:=ChangeCapFamily.ChangeCapFamily.
Section Family.
Context `{Univalence}(T:O.R.base)(d:O.M.diagonals T).
Local Ltac signed k:=let t:=eval cbv beta iota zeta delta [O.diagonal HexagonPolarAssembly.HexagonPolarAssembly.diagonal_polar_chart] in (O.diagonal T d) in
 lazymatch t with @signed_tour_chart ?U ?Z ?C ?X ?a ?r ?f ?cm ?ar ?tour=>k U f cm ar tour end.
Local Ltac diagram k:=signed ltac:(fun U f cm ar tour=>let m:=eval cbv beta iota zeta delta [G.equivariant] in cm in
 lazymatch m with @polar_projection_commutes ?u ?D ?I ?labels ?poles ?E ?f ?b ?q ?uq ?sq ?h=>
 k u D I labels poles E f b q uq sq h ar tour end).
Let D:=ltac:(diagram ltac:(fun u D I labels poles E f b q uq sq h ar tour=>exact D)).
Let I:Set:=O.R.axes T.
Let labels (z:D)(k:I):BAut@{Set _} Bool:=ChartMonodromy.sign_at z.1 k.
Let L(z:D)(k:I):Set:=(labels z k).1.
Let X(z:D):Set:=signed_axis_sphere I (L z).
Let Y(z:D):Set:=ltac:(diagram ltac:(fun u D I labels poles E f b q uq sq h ar tour=>exact (Join (poles z) (E z)))).
Definition original (z:D):X z<~>Y z:=G.chart T z.
Local Ltac parts z k:=let t:=eval cbv beta iota zeta delta [original G.chart PolarCharts.PolarCharts.diagonal_chart] in (original z) in M.extract t k.
Definition cap (z:D):X z<~>Y z.
Proof. parts z ltac:(fun post S hs P hv lab edge face disks=>exact (post oE M.E.colored P hv lab edge face disks)). Defined.
Definition compare (z:D):original z==cap z.
Proof. parts z ltac:(fun post S hs P hv lab edge face disks=>
 exact (M.agrees (L z) (SignedFamilyGraphs.SignedFamilyGraphs.rank_graph T (labels z)) hv lab edge face disks post)). Defined.
Definition nodes (z:D):Set:=ltac:(parts z ltac:(fun post S hs P hv lab edge face disks=>exact (equator_nodes lab))).
Definition beta (z:D)(v:nodes z):cap z
 (ColoredCaps.ColoredCaps.flag_point (signed_axis_presentation I (L z)) v.1)=joinr(gq v).
Proof. parts z ltac:(fun post S hs P hv lab edge face disks=>
 exact (V.on_polygon (L z) hv lab edge face v)). Defined.
Definition replacement:=ltac:(diagram ltac:(fun u D I labels poles E f b q uq sq h ar tour=>
 exact (@A.same u D I labels poles E b q uq sq h ar tour original cap compare))).
End Family.
End ExplicitDiagonalFamily.
