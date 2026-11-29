From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require MarkedAngularReading CapNormalGauge.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MarkedCapCoordinates.
Module M:=MarkedCoordinateMaps.MarkedCoordinateMaps.
Module R:=MarkedAngularReading.MarkedAngularReading.
Module G:=CapNormalGauge.CapNormalGauge.
Section Cap.
Context `{Funext}{X Q C A S:Type}{src:Bool->X}(raw:X->Join S Q)(polygon:Q->C)
 (j:Join Bool A<~>C)(node:Bool->Q)(vertex:forall b,raw(src b)=joinr(node b)).
Context (c:Bool->C)(at_node:forall b,polygon(node b)=c b)(pole:forall b,c b=j(joinl b)).
Let cap:=functor_join (idmap:S->S) polygon.
Let read:=functor_join (idmap:S->S) j^-1.
Let cell:=functor_join (idmap:S->S) (j^-1 o polygon).
Let angle (b:Bool):=ap j^-1 (at_node b) @ (ap j^-1 (pole b) @ eissect j (joinl b)).
Definition marked_cap:M.maps src (fun b=>@joinr S C (j(joinl b))):=
 (cap o raw; fun b=>(ap cap (vertex b) @ ap joinr (at_node b)) @ ap joinr (pole b)).
Definition marked_cell:M.maps src (fun b=>@joinr S (Join Bool A) (joinl b)):=
 (cell o raw;fun b=>ap cell (vertex b) @ ap joinr (angle b)).
Definition polygon_coordinates: R.read j marked_cap=marked_cell.
Proof.
 apply M.to_path. exists (fun x=>(functor_join_compose (idmap:S->S) polygon (idmap:S->S) j^-1 (raw x))^).
 intro b. cbn [marked_cell marked_cap R.read pr2].
 refine (concat_p_pp _ _ _ @ _).
 refine (G.angular polygon j (raw(src b)) (node b) (joinl b) (vertex b) (c b) (at_node b)
  (ap j^-1 (pole b) @ eissect j (joinl b)) (angle b) 1 @ _).
 rewrite (ap_pp read (ap cap (vertex b) @ ap joinr (at_node b)) (ap joinr (pole b))).
 rewrite (ap_pp (@joinr S (Join Bool A)) (ap j^-1 (pole b)) (eissect j (joinl b))).
 refine (concat_p_pp _ _ _ @ _).
 apply whiskerR. apply whiskerL.
 exact ((ap_compose j^-1 (@joinr S (Join Bool A)) (pole b))^ @ ap_compose (@joinr S C) read (pole b)).
Defined.
End Cap.
End MarkedCapCoordinates.
