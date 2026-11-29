From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Homotopy Require Import Join.
Require Import AxisCharts PolygonPolarChart.
Require HexagonChartOnFlag HexagonSourceAtChart NormalizedTourOnSource ExplicitDiagonalAnchor EquatorPermutations PolygonTourSigns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitDiagonalSetup.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Module S:=HexagonFlagNormalization.HexagonFlagNormalization.
Local Notation between_nodes:=HexagonSourceAtChart.HexagonSourceAtChart.between.
Local Notation at_node:=ExplicitDiagonalAnchor.ExplicitDiagonalAnchor.computation.
Local Notation cap_explicit:=ExplicitDiagonalFamily.ExplicitDiagonalFamily.cap.
Local Notation change_chart:=ExplicitDiagonalFamily.ExplicitDiagonalFamily.replacement.
Local Notation signed_reading:=NormalizedTourOnSource.NormalizedTourOnSource.certificate.
Section Flag.
Context `{Univalence}(T:O.R.base)(i:O.R.axes T)(d:O.M.diagonals T).
Local Existing Instance RotatingChart.are_axes.
Local Existing Instance RotatingChart.axes_decidable.
Let between:=between_nodes T i d.
Let z:=ltac:(let t:=type of between in lazymatch t with (_ @ ?step) @ _ = _=>
 lazymatch step with ?f ?z=>exact z end end).
Let sq:=at_node T d z.
Local Notation j:=(S.diagonal_flag_equator T i d).
Local Notation opp:=(FlagHexagonGeometry.FlagHexagonGeometry.opposite_pole T d).
Let marked:=fun b=>MarkedAntipode.MarkedAntipode.draw@{Set Set} (O.R.signs T) (SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d b).
Local Ltac chart k:=let t:=type of (change_chart T d) in
 let term:=lazymatch t with _ = ?c=>eval cbv beta zeta in c end in
 lazymatch term with @signed_tour_chart ?U ?Z ?D ?X ?a ?r ?cap ?comm ?ar ?tour => k U Z D X a r cap comm ar tour end.
Local Opaque O.R.rotation_group O.R.axes O.R.signs O.W.sign_chart SignedFlags.signed_axis_sphere
 SignedAntipode.signed_axis_antipode PolarCharts.PolarCharts.diagonal_chart
 ColoredCaps.ColoredCaps.flag_point HexagonPolarAssembly.HexagonPolarAssembly.signed_arc
 DiagonalCharts.equator HexagonMonodromy.HexagonMonodromy.sub Hemisphere.equator_graph DiagonalPolarMonodromy.DiagonalPolarMonodromy.chart
 ChartMonodromy.polar_projection_commutes cap_explicit.
Local Ltac align x y:=tryif constr_eq x y then idtac else lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>align f g;align a b|_=>idtac end
 | _=>first [constr_eq x y| first [is_const x;is_const y;unify x y |idtac]] end.
Local Ltac terms k:=let ty:=type of sq in lazymatch ty with
 @ap _ _ ?raw _ ?y ?shift @ ?ps = (?cm ?x @ ap _ ?pn) @ @ap _ _ _ _ ?south ?q =>
 let reduced:=eval hnf in raw in let cap:=lazymatch reduced with (fun x=>@equiv_fun _ _ ?e x)=>e | @equiv_fun _ _ ?e=>e end in
 let t:=type of q in lazymatch t with ?act ?north = _=>k cap cm x y shift pn ps north south q end end.
Let begin:=ltac:(chart ltac:(fun U Z D X a r model cm0 arc tour=>
 terms ltac:(fun cap cm x y step pn ps n k q=>exact (@signed_reading U Z D X a r cap cm arc tour
 j opp (S.south T i d) (S.halves T i d) (EquatorPermutations.fixed_point_free_swap Z opp
   (PolygonTourSigns.PolygonTourSigns.hex_pole_apart T d)))))).
Definition endpoints:=ltac:(terms ltac:(fun cap cm x y shift pn ps n k q=>exact (begin x y shift n k q))).
Definition positive_type:Type:=ltac:(let t:=type of endpoints in lazymatch t with forall _:?P,_=>exact P end).
Definition at_nodes (hn:positive_type):=ltac:(terms ltac:(fun cap cm x y shift pn ps n k q=>exact (endpoints hn pn ps sq))).
End Flag.
End ExplicitDiagonalSetup.
