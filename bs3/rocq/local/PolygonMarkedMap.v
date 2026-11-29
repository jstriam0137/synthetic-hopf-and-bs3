From HoTT Require Import Basics Types Truncations Pointed.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.Spaces Require Import Spheres.
From HoTT.WildCat Require Import Core Universe Equiv.
Require Import ProjectivePlane UniversalAxis PolygonSemicircles PolygonMarkedChart AngularAnchor.
Require NormalizeMarkedChart SharedRadiusAtPoles ChartReadingAtVertex SwappedRayGauge FlagAngleTransport.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PolygonMarkedMap.
Module M:=NormalizeMarkedChart.NormalizeMarkedChart.
Module S:=SharedRadiusAtPoles.SharedRadiusAtPoles.
Module G:=SwappedRayGauge.SwappedRayGauge.
Module A:=AngularAnchor.AngularAnchor.
Module R:=ChartReadingAtVertex.ChartReadingAtVertex.
Section Polygon.
Universe i.
Context `{Univalence}(T:two_point_sets@{i Set Set Set})(C:Set)(m:merely(Sphere@{Set} 1=C:>Set))
 (a:C->C)(arc:T.1->forall z,z=a z)
 (tour:merely {y:C & {s:Bool<~>T.1 & IsEquiv(polygon_tour T C a arc y s)}})
 (j:Join Bool T.1<~>C)(perm:T.1<~>T.1).
Let v:=j(joinl true).
Context (s:a v=j(joinl false))(halves:forall t,arc t v @ s=ap j (zigzag true false (perm t)))
 (tau:T.1<~>T.1)(rename:perm=tau).
(* Share the universe instances of the angular chart in the normalization and its two endpoint laws. *)
Universe v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41.
Let cross:=A.marked_cross@{i v0 v1 v2 v3 v4 v5 i v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} T C m a (PolygonSemicircles.polygon_chart@{i Set Set Set v0 Set Set Set v31 v32 Set i i Set Set Set Set Set v33 v34 Set Set Set Set Set v35 Set Set Set v36 v37 Set Set Set Set Set Set} T C m a arc tour)
 (PolygonSemicircles.polygon_north@{i Set Set Set v0 Set Set Set v32 Set i i Set Set Set Set Set v34 Set Set Set Set Set v35 Set Set Set v36 v37 Set Set Set Set Set Set v31 v33} T C m a arc tour) (PolygonSemicircles.polygon_south@{i Set Set Set v0 Set Set Set v32 Set i i Set Set Set Set Set v34 Set Set Set Set Set v35 Set Set Set v36 v37 Set Set Set Set Set Set v31 v33} T C m a arc tour) v.
Let reading0:=S.marked@{i v0 v38 v32 v39 v40 v41 v33 v31 v1 v2 v3 v4 v5 v34 v35 v36 v37 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 _ _ _ _ _ _ _ _ _ _ _ _ _ i v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 i} T C m a arc tour j perm s halves tau rename.
Let near:=S.north@{i v0 v38 v32 v39 v40 v41 v33 v31 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v1 v2 v3 v4 v5 v34 v35 v36 v37 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30} T C m a arc tour j perm s halves tau rename.
Let far:=S.south@{i v0 v38 v32 v39 v40 v41 v33 v31 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v1 v2 v3 v4 v5 v34 v35 v36 v37 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30} T C m a arc tour j perm s halves tau rename.
Let e:=ltac:(let ty:=type of cross in lazymatch ty with
 (@A.recenter_cross _ _ _ _ (@equiv_fun _ _ ?e _) _ _ @ _) = _ =>exact e end).
Let b:=polygon_polar_class T C m a arc tour.
Let angle:=FlagAngleTransport.FlagAngleTransport.angle T tau.
Let raw:=equiv_functor_join (equiv_idmap:T.1<~>T.1) e.
Let target:=(equiv_functor_join (equiv_idmap:T.1<~>T.1) angle) oE
  (equiv_functor_join (equiv_idmap:T.1<~>T.1) j^-1).
Let norm:=reading0.
Context {X:Set}(cap:X<~>Join T.1 C)(src:Bool->X).
Let node (b:Bool):C:=if b then v else a v.
Context (beta:forall bit,cap(src bit)=joinr(node bit)).
Let NF (bit:Bool):=ap raw (beta bit).
Definition ray_gauge (bit:Bool):=
 match bit as b return j^-1(node b)=joinl b with
 | true=>eissect j (joinl true)
 | false=>ap j^-1 s @ eissect j (joinl false) end.
Let NG (bit:Bool):=ap target (beta bit) @ G.gauge T C j tau (node bit) bit (ray_gauge bit).

Local Ltac with_marks k:=let ty:=type of cross in
 lazymatch ty with (@A.recenter_cross ?X ?or ?k0 ?half ?n ?s ?t @ ?w) = (ap _ ?u @ ?standard) =>
 let ty':=type of standard in lazymatch ty' with _ @ ?an = ?as_ => k k0 n s t an as_ standard u w end end.
Local Opaque polar_halfturn polar_radius UniversalAxis.common_signs polar_semicircle_antipode
 PolygonSemicircles.polygon_chart AngleAtPoles.AngleAtPoles.endpoint.
Let assemble:=ltac:(with_marks ltac:(fun k n s t an as_ standard u w=>
 exact (M.normalized src T k n s t an as_ standard u w cross))).
Let f:ltac:(let t:=type of assemble in lazymatch t with forall f:?F,_ => exact F end).
Proof. simple refine (equiv_functor_join _ _ oE cap).
 - exact equiv_idmap.
 - exact e.
Defined.
Let start:=assemble f.
Let g:ltac:(let t:=type of start in lazymatch t with forall g:?G,_ => exact G end).
Proof. simple refine (equiv_functor_join _ _ oE (equiv_functor_join (equiv_idmap:T.1<~>T.1) j^-1 oE cap)).
 - exact equiv_idmap.
 - exact angle.
Defined.
Let pair:=start g.
Let NF':ltac:(let ty:=type of pair in lazymatch ty with forall nf:?N,_=>exact N end).
Proof. intros []; [exact (NF true)|exact (NF false)]. Defined.
Let NG':ltac:(let ty:=type of (pair NF') in lazymatch ty with forall ng:?N,_=>exact N end).
Proof. intros []; [exact (NG true)|exact (NG false)]. Defined.
Let h:=fun x=>norm (cap x).
Let with_endpoints:=pair NF' NG'.
Let H':ltac:(let t:=type of with_endpoints in lazymatch t with forall h:?D,_=>exact D end).
Proof.
 intro z. exact (h z).
Defined.
Let with_maps:=with_endpoints H'.
Let cert:ltac:(let t:=type of with_maps in lazymatch t with forall c:?D,_=>exact D end).
Proof.
 intros [].
 - pose (r:=near).
   refine (R.at_vertex raw _ target norm (beta true) _ _ r).
 - pose (r:=far).
   refine (R.at_vertex raw _ target norm (beta false) _ _ r).
Defined.
Definition normalized:=with_maps cert.
Let pull:=equiv_functor_join (equiv_idmap:T.1<~>T.1) j^-1.
Definition flag_ray (bit:Bool):pull (cap(src bit))=joinr(joinl bit):=
 ap pull (beta bit) @ ap joinr (ray_gauge bit).
Let angular:=equiv_functor_join (equiv_idmap:T.1<~>T.1) angle.
Let endpoint (bit:Bool):angular (joinr(joinl bit)) = M.dst (T;M.I.normalized T) bit.
Proof. destruct bit; [exact (ap joinr (AngleAtPoles.AngleAtPoles.endpoint T tau true))|
 exact (ap joinr (AngleAtPoles.AngleAtPoles.endpoint T tau false))]. Defined.
Let final (bit:Bool):=ap angular (flag_ray bit) @ endpoint bit.
Let new_mark:=M.in_normalized src (T;(g;final)).
Definition normalized_rays:ltac:(let h:=type of normalized in lazymatch h with ?u = _ =>exact (u=new_mark) end).
Proof.
 refine (normalized @ _). unfold new_mark,M.in_normalized,M.in_one.
 refine (ap (fun gauge=>(_ ;(g;gauge))) (path_forall NG' final _)). 
 intros []; unfold final,flag_ray; cbn [NG']; unfold NG,G.gauge.
 all: rewrite (ap_compose pull angular), ap_pp, concat_pp_p; reflexivity.
Defined.
End Polygon.
End PolygonMarkedMap.
