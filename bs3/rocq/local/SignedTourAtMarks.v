From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
From HoTT.Spaces.BAut Require Import Bool.
Require Import UniversalAxis PolygonPolarChart PolygonSemicircles ProjectivePlane PolarAssembly.
Require Import PolygonMarkedChart.
Require MarkedSignedChartLaw MarkedTourNormalization CalibratedChartAgreement.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SignedTourAtMarks.
Module K:=CalibratedChartAgreement.CalibratedChartAgreement.
Module M:=MarkedTourNormalization.MarkedTourNormalization.
Module L:=MarkedSignedChartLaw.MarkedSignedChartLaw.
Section Tour.
Context `{Univalence}(Z:BAut@{Set _} Bool)(C X:Set)(a:C->C)(r:X->X)
 (cap:X<~>Join Z C)(comm:cap o r==functor_join (negb_baut_bool Z) a o cap)(arc:Z->forall y,y=a y)
 (tour:merely {y:C & {s:Bool<~>Z & IsEquiv(polygon_tour(polar_labels Z) C a arc y s)}}).
Let chart:=signed_tour_chart Z C X a r cap comm arc tour.
Context (j:Join Bool Z<~>C)(perm:Z<~>Z).
Let v:=j(joinl true).
Context (s:a v=j(joinl false))(halves:forall t,arc t v @ s=ap j (zigzag true false (perm t)))
 (signed:negb_baut_bool Z==perm)(src:Bool->X)(move:r(src true)=src false).
Context (n k:C)(q:a n=k)(hn:n=v)(pn:cap(src true)=joinr n)(ps:cap(src false)=joinr k)
 (sq:ap cap move @ ps=comm (src true) @ ap (functor_join (negb_baut_bool Z) a) pn @ ap joinr q).
Let hs:=q^ @ ap a hn.
Definition beta (bit:Bool):cap(src bit)=joinr(if bit then v else a v).
Proof. destruct bit; [exact (pn @ ap joinr hn)|exact (ps @ ap joinr hs)]. Defined.
Let reading:=M.normalized_rays Z C X a cap arc tour j perm s halves signed src beta.
Definition raw:=ltac:(let t:=type of reading in lazymatch t with ?l = _=>exact l end).
Local Opaque polar_semicircle_class polar_semicircle_chart polar_semicircle_antipode marked_angular_coordinate
 PolygonSemicircles.polygon_chart PolygonSemicircles.polygon_north PolygonSemicircles.polygon_south polar_halfturn polar_radius.
Local Ltac angular f k:=lazymatch f with @equiv_compose' _ _ _ (@equiv_functor_join _ _ _ _ ?l ?e) _=>k e end.
Let angular_source:=ltac:(let t:=eval cbv beta iota zeta delta [chart signed_tour_chart polar_chart_of_polygon] in chart in
 lazymatch t with (?b;(?f;?c))=>angular f ltac:(fun e=>exact e) end).
Let angular_pointed:=ltac:(let t:=eval cbv delta [raw] in raw in lazymatch t with ?one ?src ?T (?l;(?f;?nf))=>
 angular f ltac:(fun e=>exact e) end).
Local Ltac sync_atoms x y:=
 lazymatch x with ?f ?a=>lazymatch y with ?g ?b=>sync_atoms f g; sync_atoms a b end
 | _=>first [constr_eq x y| first [is_const x; is_const y; unify x y | idtac]] end.
Let angle_equal:=ltac:(
 let x:=eval cbv beta iota zeta delta [angular_source polygon_polar_equator] in angular_source in
 let y:=eval cbv beta iota zeta delta [angular_pointed polygon_polar_equator] in angular_pointed in
 sync_atoms x y; exact ((idpath angular_source):angular_source=angular_pointed)).
Local Opaque K.M.maps K.N.dst K.I.base polar_coeff polar_circle polar_sphere.
Let action_type:=K.action r src raw.
Definition action:action_type:=chart.2.2.
Let marked:=L.marked Z C X a r cap comm arc tour (src true) (src false) move n k v q hn pn ps sq.
Definition coherent:K.anchored r src move raw action.
Proof.
 let t:=type of marked in lazymatch t with _ = _ @ @ap _ _ _ _ _ ?step =>
 let u:=eval cbv delta [raw] in raw in lazymatch u with ?one ?src ?T ((?k;(?n;(?s;?ray)));(?f;?nf))=>
 let l:=eval cbv beta iota zeta delta [polygon_polar_antipode] in step in
 let rr:=eval cbv beta iota zeta delta [polygon_polar_antipode] in ray in sync_atoms l rr end end.
 exact marked.
Defined.
Definition normalizes:=reading.
Local Transparent K.I.base K.M.maps K.N.dst.
Definition presents:K.chart r src raw action=chart.
Proof. reflexivity. Defined.
Let target:=ltac:(let h:=type of reading in lazymatch h with _ = ?m=>exact m end).
Let maps:=ltac:(let t:=type of raw in exact t).
Definition certificate:
 {m:maps & {act:K.action r src m &
 (K.anchored r src move m act * ((K.chart r src m act=chart) * (m=target)))%type}}.
Proof. exists raw,action. exact (coherent,(presents,normalizes)). Defined.
End Tour.
End SignedTourAtMarks.
