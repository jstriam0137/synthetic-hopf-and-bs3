From HoTT Require Import Basics Types Truncations HSet.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require Import AxisCharts ChartMonodromy.
Require FlagHexagonJoin HexagonFlagNormalization SquareFlagNormalization SubdivisionNodeTransport MarkedCocycleAtRay SquareEndpointRelabel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PolygonNormalEndpointPaths.
Module R:=SquareFlagNormalization.SquareFlagNormalization.R.
Module M:=SquareFlagNormalization.SquareFlagNormalization.M.
Module S:=SquareFlagNormalization.SquareFlagNormalization.
Module D:=HexagonFlagNormalization.HexagonFlagNormalization.
Module J:=FlagHexagonJoin.FlagHexagonJoin.
Module B:=MarkedCocycleAtRay.MarkedCocycleAtRay.
Definition inverse_image {X Y Z:Type}(f:X->Y)(g:Y->Z){x y:X}(p:x=y):
 (ap g (ap f p^))^=ap (g o f) p.
Proof. destruct p. reflexivity. Defined.
Definition cancel_step {A:Type}(a:A->A){i i' j j' w:A}
 (n:i=i')(s:j=j')(actual:a i'=w)(f:w=j')(q:a i'=w)(change:actual=q):
 (q^ @ ap a n^) @ ((ap a n @ (actual @ f)) @ s^)=f @ s^.
Proof. destruct change. rewrite ap_V,!concat_pp_p,!concat_V_pp. reflexivity. Defined.
Section Flag.
Context `{Univalence}(T:R.base)(i:R.axes T)(d:M.diagonals T).
Local Existing Instance RotatingChart.are_axes.
Local Existing Instance RotatingChart.axes_decidable.
Let zv:=inl (J.shared_corner T i d):HexagonMonodromy.HexagonMonodromy.nodes T (HexagonMonodromy.HexagonMonodromy.b T d).
Local Notation hexsub:=(HexagonMonodromy.HexagonMonodromy.sub T).
Let diagonal:=SubdivisionNodeTransport.SubdivisionNodeTransport.at_vertex
 (HexagonMonodromy.HexagonMonodromy.source T) (HexagonMonodromy.HexagonMonodromy.target T)
 hexsub (HexagonMonodromy.HexagonMonodromy.q T d) zv.
Definition diagonal_south:=D.south T i d.
Definition diagonal_gauge:ltac:(let ty:=type of diagonal in lazymatch ty with ?sub = ?q=>
 exact ((q^ @ 1) @ diagonal_south=1) end).
Proof.
 rewrite concat_p1. lazymatch type of diagonal with ?sub = ?q=>exact (ap (concat q^) diagonal @ concat_Vp q) end.
Defined.
Local Notation axis_node:=(FlagNormalChart.FlagNormalChart.nodes T i d (inr(inl true))).
Local Notation coords:=(SquareSemicircles.SquareSemicircles.labels T).
Let axial:=SubdivisionNodeTransport.SubdivisionNodeTransport.at_vertex
 (EquatorSignChange.source i) (EquatorSignChange.target i) (EquatorSignChange.sub i)
 (ChartMonodromy.coordinate_loop coords) axis_node.
Local Notation bridge:=(S.bridge T i d).
Local Notation sub:=(EquatorSignChange.sub i (SquareSemicircles.SquareSemicircles.labels T)).
Local Notation a:=(coordinate_equator_flip i (R.signs T) (S.W.sign_chart T)).
Local Notation finite:=((ap sub (ap coeq (S.endpoint T i d)))^).
Local Ltac south_parts k:=let t:=eval cbv beta zeta delta [S.south S.move_south S.south_coord] in (S.south T i d) in
 lazymatch t with (ap ?fa ?pos @ (?actual @ ?fin)) @ ?neg^=>k fa pos neg actual fin end.
Local Ltac subdivision_at_endpoint actual k:=
 let r:=eval cbv beta zeta delta [S.subdivision S.node EquatorSignChange.square_subdivision_reversal] in actual in
 lazymatch r with (?p^)^ =>
 lazymatch p with @EquatorSignChange.subdivision_flip ?D0 ?V ?E ?C ?f ?g ?sub0 ?s ?q0 (@coeq _ _ _ _ ?z) =>
 let law:=constr:(@SubdivisionNodeTransport.SubdivisionNodeTransport.at_vertex D0 V E C f g sub0 s q0 z) in
 lazymatch type of law with _ = ?q => k p q law end end end.
Definition axial_gauge:=ltac:(south_parts ltac:(fun fa pos neg actual fin=>
 subdivision_at_endpoint actual ltac:(fun p q law=>
 exact(cancel_step fa pos neg actual fin q (inv_V p @ law))))).
Local Ltac identity_at_bridge e k:=
 let t:=eval cbv beta iota zeta delta [S.bridge FlagNormalReversal.FlagNormalReversal.sub_choice] in e in
 lazymatch t with ap10_equiv (ap011 ?f ?p ?q) ?z=>
 lazymatch type of p with ?u=_=>lazymatch type of q with ?v=_=>
 let law:=constr:(SquareEndpointRelabel.SquareEndpointRelabel.constant f p q z (f u v z) (fun i j=>1)) in
 k law end end end.
Definition axial_reindex:=ltac:(
 lazymatch type of axial_gauge with _=((ap ?s (ap ?g ?neg))^ @ ?b^)=>
 let n:=eval cbv beta zeta delta [S.endpoint] in neg in lazymatch n with ?eta^=>
 identity_at_bridge b ltac:(fun pb=>
 let fin:=constr:(inverse_image g s eta) in
 exact (axial_gauge @ ap011 concat fin (ap inverse pb))) end end).
End Flag.
End PolygonNormalEndpointPaths.
