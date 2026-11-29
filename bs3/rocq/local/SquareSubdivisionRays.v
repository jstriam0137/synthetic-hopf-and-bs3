From HoTT Require Import Basics Types HSet Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require Import AxisCharts SignedFlags ChartMonodromy EquatorPolygon.
Require SquareCommonSource SquareFlagNormalization SquareSubdivisionAnchor PolygonNormalEndpointPaths SubdivisionFlagRays.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SquareSubdivisionRays.
Module A:=SquareSubdivisionAnchor.SquareSubdivisionAnchor.
Module F:=SquareFlagNormalization.SquareFlagNormalization.
Module C:=SquareCommonSource.SquareCommonSource.
Module N:=SubdivisionFlagRays.SubdivisionFlagRays.
Module B:=PolygonNormalEndpointPaths.PolygonNormalEndpointPaths.
Section Rays.
Context `{Univalence}(T:F.R.base)(i:F.R.axes T)(d:F.M.diagonals T).
Local Existing Instance RotatingChart.are_axes.
Local Existing Instance RotatingChart.axes_decidable.
Let I:Set:=F.R.axes T.
Let L:I->Set:=F.R.signs T.
Let h:=F.W.sign_chart T.
Local Notation labels:=(SquareSemicircles.SquareSemicircles.labels T).
Local Notation z b:=(FlagNormalChart.FlagNormalChart.nodes T i d (inr(inl b))).
Let Z:Set:=EquatorSignChange.V i labels.
Let vertex(w:Z):=(@EquatorPolygon.square_nodes _ I (RotatingChart.are_axes T) (RotatingChart.axes_decidable T)
 L (fun k=>trunc_el_baut(labels k)) i w).1.
Let draw:=MarkedAntipode.MarkedAntipode.draw@{Set Set} L.
Local Notation sub:=(EquatorSignChange.sub i labels).
Let angle(w:Z):axis_equator L i:=sub (coeq w).
Local Notation j:=(FlagNormalChart.FlagNormalChart.axis_flag_equator T i d).
Local Notation anti:=(coordinate_equator_flip i L h).
Local Notation normal:=(SquareTriangleSectors.SquareTriangleSectors.normal_vertex T i d).
Local Notation eta:=(FlagNormalReversal.FlagNormalReversal.node_commutes T i d (inr(inl true))).
Local Notation bridge b:=((F.bridge T i d (joinl b))^).
Let moved:=transport (EquatorSignChange.V i) (ChartMonodromy.coordinate_loop labels) (z true).
Let angular:=A.angular i L h (z true).
Let q:=ltac:(let t:=type of angular in lazymatch t with _ = ?p=>exact p end).
Let south:=F.south T i d.
Context (cap:signed_axis_sphere@{Set Set Set Set Set} I L -> Join (L i) (axis_equator L i))
 (beta:forall w:Z,cap(draw(vertex w))=joinr(angle w)).
Let hv:=@PolarCharts.PolarCharts.vertex_set _ I (RotatingChart.are_axes T) L
 (fun k=>trunc_el_baut(labels k)).
Local Opaque F.R.axes F.R.signs F.R.rotation_group F.W.sign_chart
 FlagNormalChart.FlagNormalChart.axis_flag_equator EquatorSignChange.sub
 EquatorPolygon.axis_equator_subdivision ChartMonodromy.coordinate_loop.
Let pos:vertex(z true)=normal true:=C.north T i d.
Let neg:vertex moved=normal false:=C.south T i d.
Let fin:vertex(z false)=normal false:=C.encoding T i (z false).
Definition north:=N.north vertex draw angle cap beta j normal (z true) pos (bridge true).
Definition northern:=ltac:(lazymatch type of north with _ = ?ray ?hn=>
 lazymatch hn with ?br^=>
 let t:=eval cbv beta iota zeta delta [F.bridge FlagNormalReversal.FlagNormalReversal.sub_choice] in br in
 lazymatch t with ap10_equiv (ap011 ?functor ?p ?q) ?x=>
 lazymatch type of p with ?u=_=>lazymatch type of q with ?v=_=>
 let same:=constr:(SquareEndpointRelabel.SquareEndpointRelabel.constant functor p q x (functor u v x) (fun i j=>1)) in
 exact(north @ ap ray (ap inverse same)) end end end end end).
Let gauge:=B.axial_reindex T i d.
Definition southern:=ltac:(
 lazymatch type of gauge with ((?q0^ @ ap ?a0 ?hn) @ ?s0)=(ap ?ang ?e @ ?hm)=>
 lazymatch type of e with @paths _ ?nm ?nn=>
 lazymatch type of hn with _ = @equiv_fun _ _ ?j0 _=>
 let start:=constr:(N.south hv vertex draw angle cap beta j0 normal (z true) nm nn) in idtac "nodes";
 let relocate:=constr:(start e neg fin a0) in idtac "vertices";
 let endpoints:=constr:(relocate q0 hn) in idtac "angles";
 let charted:=constr:(endpoints s0 hm) in idtac "endpoints";
 exact (charted gauge) end end end).
End Rays.
End SquareSubdivisionRays.
