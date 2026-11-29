From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Colimits Require Import GraphQuotient Coeq.
From HoTT.Spaces.Finite Require Import Finite.
From HoTT.Universes Require Import BAut.
From HoTT.Homotopy Require Import Join.
Require Import Hemisphere SignedFlags DiagonalCharts ChartMonodromy.
Require OctahedralPolarCharts PolygonPolarChart HexagonPolarAssembly EquatorPolygon SubdivisionNodeTransport DiagonalPolarMonodromy CapEquatorBeta PolarCapAnchor.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SmallHexagonAnchor.
Module C:=DiagonalPolarMonodromy.DiagonalPolarMonodromy.
Module K:=C.K.
Module R:=C.R.
Module G:=C.D.
Module B:=CapEquatorBeta.CapEquatorBeta.
Module P:=PolarCapAnchor.PolarCapAnchor.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Section Diagonal.
Context `{Univalence}(T:R.base)(d:G.M.diagonals T).
Let I:Set:=R.axes T.
Let mon:=ltac:(let t:=eval cbv beta iota zeta delta [O.diagonal HexagonPolarAssembly.HexagonPolarAssembly.diagonal_polar_chart] in (O.diagonal T d) in
 lazymatch t with @PolygonPolarChart.signed_tour_chart _ _ _ _ _ _ _ ?comm _ _=>exact comm end).
Local Ltac read_mon k:=
 let t:=eval cbv beta zeta delta [mon C.equivariant] in mon in
 lazymatch t with @polar_projection_commutes ?u ?D ?I ?U ?S ?E ?f ?b ?q ?uq ?sq ?h=>
 k u D I U S E f b q uq sq h end.
Let D:=ltac:(read_mon ltac:(fun u D I U S E f b q uq sq h=>exact D)).
Let U:D->I->BAut@{Set _} Bool:=fun z i=>ChartMonodromy.sign_at z.1 i.
Let S:D->BAut@{Set _} Bool:=fun z=>ChartMonodromy.pole_set z.1.
Let L:D->I->Set:=fun z i=>(U z i).1.
Let ch:=ltac:(read_mon ltac:(fun u D I U S E f b q uq sq h=>exact f)).
Let X (z:D):=ltac:(let t:=type of (ch z) in lazymatch t with ?V->_=>exact V end).
Let E:=ltac:(read_mon ltac:(fun u D I U S E f b q uq sq h=>exact E)).
Local Ltac graph_at z k:=let t:=eval cbv beta zeta delta [E K.boundary DiagonalCharts.equator Hemisphere.equator_graph FanCollapse.graph] in (E z) in
 lazymatch t with @GraphQuotient ?V ?arc=>k V arc end.
Let N(z:D):=ltac:(graph_at z ltac:(fun V arc=>exact V)).
Local Ltac geom z k:=let t:=eval cbv beta zeta delta [E K.boundary] in (E z) in
 lazymatch t with @DiagonalCharts.equator ?fn ?ii ?ss ?fi ?fs ?ih ?ot ?ls ?side=>k fn ii ss fi fs ih ot ls side end.
Let polygon (z:D):_ -> E z:=K.sub T z.
Local Ltac polygon_nodes z k:=let h:=type of (polygon z) in lazymatch h with
 (@Coeq ?F ?V ?l ?r) -> _=>k V F l r end.
Let Z(z:D):=ltac:(polygon_nodes z ltac:(fun V F l r=>exact V)).
Let a (z:D)(w:Z z):E z:=ltac:(polygon_nodes z ltac:(fun V F l r=>exact (polygon z (@coeq F V l r w)))).
Let inc (z:D)(w:Z z):N z:=ltac:(let t:=eval hnf in (a z w) in
 lazymatch t with @Coeq.coeq _ _ _ _ ?v =>exact v | @gq _ _ ?v=>exact v end).
Let v (z:D)(w:Z z):X z:=ColoredCaps.ColoredCaps.flag_point _ (inc z w).1.
Local Opaque K.b K.q R.rotation_group R.axes G.M.diagonals.
Let beta (z:D)(w:Z z):ch z (v z w)=joinr (a z w):=
 @B.diagonal_equator_beta H I (S z).1 (G.finite_axes T) z.2
   (G.axes_inhabited T) (G.others_exist T) (L z) (fun i=>(z.1.2 i).2)
   (C.PC.three T) (C.small_poles T z) (inc z w).
Definition computation:=ltac:(read_mon ltac:(fun u D I U S E f b q uq sq h=>
 exact (@P.commutes u D I U S E f b q uq sq h Z v a beta))).
Definition angular:= @SubdivisionNodeTransport.SubdivisionNodeTransport.at_vertex D Z (K.flags T) E
 (K.source T) (K.target T) (K.sub T) (K.b T d) (K.q T d).
End Diagonal.
End SmallHexagonAnchor.
