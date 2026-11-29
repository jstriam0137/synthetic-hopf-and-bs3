From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Homotopy Require Import Join.
Require Import AxisCharts PolygonPolarChart.
Require SquareChartOnFlag SquareCommonSource NormalizedTourOnSource ExplicitSquareAnchor EquatorPermutations PolygonTourSigns.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ExplicitSquareTour.
Module O:=OctahedralPolarCharts.OctahedralPolarCharts.
Module S:=SquareFlagNormalization.SquareFlagNormalization.
Local Notation between_nodes:=SquareCommonSource.SquareCommonSource.between.
Local Notation at_node:=ExplicitSquareAnchor.ExplicitSquareAnchor.computation.
Local Notation cap_explicit:=ExplicitSquareFamily.ExplicitSquareFamily.cap.
Local Notation change_chart:=ExplicitSquareFamily.ExplicitSquareFamily.replacement.
Local Notation signed_reading:=NormalizedTourOnSource.NormalizedTourOnSource.certificate.
Section Flag.
Context `{Univalence}(T:O.R.base)(i:O.R.axes T)(d:O.M.diagonals T).
Local Existing Instance RotatingChart.are_axes.
Local Existing Instance RotatingChart.axes_decidable.
Let z:=FlagNormalChart.FlagNormalChart.nodes T i d (inr(inl true)).
Let sq:=at_node T i z.
Let between:=between_nodes T i d.
Local Notation j:=(FlagNormalChart.FlagNormalChart.axis_flag_equator T i d).
Local Notation opp:=(SquareChartOnFlag.SquareChartOnFlag.opposite_ray T i).
Let marked:=fun b=>MarkedAntipode.MarkedAntipode.draw@{Set Set} (O.R.signs T) (SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d b).
Local Ltac chart k:=let t:=type of (change_chart T i) in
 let term:=lazymatch t with _ = ?c=>eval cbv beta zeta in c end in
 lazymatch term with @signed_tour_chart ?U ?Z ?D ?X ?a ?r ?cap ?comm ?ar ?tour => k U Z D X a r cap comm ar tour end.
Local Opaque O.R.rotation_group O.R.axes O.R.signs O.W.sign_chart SignedFlags.signed_axis_sphere
 SignedAntipode.signed_axis_antipode PolarCharts.PolarCharts.axis_chart
 ColoredCaps.ColoredCaps.flag_point SquarePolarAssembly.SquarePolarAssembly.signed_arc
 axis_equator EquatorSignChange.sub Hemisphere.equator_graph EquivariantCaps.EquivariantCaps.chart
 ChartMonodromy.polar_projection_commutes cap_explicit.
Local Ltac terms k:=let ty:=type of sq in lazymatch ty with
 @ap _ _ ?raw _ ?y ?shift @ ?ps = (?cm ?x @ ap _ ?pn) @ @ap _ _ _ _ ?south ?q =>
 let reduced:=eval hnf in raw in let cap:=lazymatch reduced with
  (fun z=>@equiv_fun _ _ ?e z)=>e | @equiv_fun _ _ ?e=>e end in
 let t:=type of pn in lazymatch t with _ = joinr ?north=>k cap cm x y shift pn ps north south q end end.
Let begin:=ltac:(chart ltac:(fun U Z D X a r model cm0 arc tour=>
 terms ltac:(fun cap cm x y step pn ps n k q=>exact (@signed_reading U Z D X a r cap cm arc tour
 j opp (S.south T i d) (S.halves T i d) (EquatorPermutations.fixed_point_free_swap Z opp
   (PolygonTourSigns.PolygonTourSigns.square_pole_apart T i)))))).
Let at_nodes:=ltac:(terms ltac:(fun cap cm x y shift pn ps n k q=>
 exact (begin x y shift n k q (S.bridge T i d (joinl true))^ pn ps sq))).
Local Ltac arc k:=let t:=type of between in lazymatch t with (ap _ (?ex ^) @ _) @ ?ey = ?move=>
 k move ex ey end.
Local Transparent SignedAntipode.signed_axis_antipode.
Local Opaque SignedAntipode.sign_reversal_path.
Let with_points:=at_nodes marked.
Let with_move:=ltac:(arc ltac:(fun move ex ey=>exact (with_points move))).
Let with_north:=ltac:(arc ltac:(fun move ex ey=>exact (with_move ex))).
Let with_south:=ltac:(arc ltac:(fun move ex ey=>exact (with_north ey))).
Local Ltac align x y:=tryif constr_eq x y then idtac else lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>align f g;align a b|_=>idtac end
 | _=>first [constr_eq x y| first [is_const x;is_const y;unify x y |idtac]] end.
Let matching:ltac:(let t:=type of with_south in lazymatch t with forall _:?needed,_=>exact needed end).
Proof. let g:=match goal with |- ?p=>p end in let h:=type of between in
 lazymatch g with (_ @ ?move1) @ _ = _=>lazymatch h with (_ @ ?move2) @ _ = _=>
 align move1 move2 end end.
 exact between.
Defined.
Definition explicit_certificate:=with_south matching.
Local Ltac reading k:=let t:=type of explicit_certificate in
 lazymatch t with @FlagCertificateComparison.FlagCertificateComparison.certificate
   _ _ _ _ _ _ (?in_normal ?src (?marked ?src' ?labels ?equivalence ?ray))=>
   k labels equivalence ray end.
Definition read:=ltac:(reading ltac:(fun labels e ray=>exact e)).
Definition ray:=ltac:(reading ltac:(fun labels e path=>exact path)).
End Flag.
End ExplicitSquareTour.
