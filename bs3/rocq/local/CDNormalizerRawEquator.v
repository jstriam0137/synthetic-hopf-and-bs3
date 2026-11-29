(** The concrete two-stage reading on the common equator is a single
    reading with four independent changes of edge markings. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin.
Require CDNormalizerRawAdjustment CDCarrierEquatorialAngles CDNormalizerCarrierMarkings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerRawEquator.
Module N:=CDNormalizerRawAdjustment.CDNormalizerRawAdjustment.
Module S:=N.S.
Module R:=S.R.
Module Z:=CDCarrierEquatorialAngles.CDCarrierEquatorialAngles.
Module X:=Z.X.
Module M:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.
Module D:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Section Cone.
Let core:=(@joinl Q Unit).
Let e:=D.read_map Bool Bool.
Context `{Funext}(h:functor_join negb negb==idmap)(k b:Bool).
Let c:=X.disk_chart h b. Let d:=X.read_chart h b k.
Let src:=X.common_shape h b.
Let chart:=X.final_chart h b.
Context (z:R.observation src true false).
Let first:=R.push c true false z.
Let incidence (u:ap (e k) (R.sq (R.target c) true @ (R.sq (R.target c) false)^)=
    R.edgeQ d true @ (R.edgeQ d false)^)
  (v:ap (e k) (R.sp (R.target c) true @ (R.sp (R.target c) false)^)=
    R.edgeP d true @ (R.edgeP d false)^):=sq_GGGG (R.vmark (e k) (R.betaL d true))
  (R.vmark (e k) (R.betaL d false)) u v (sq_ap (e k) first).
Definition relabel:=ap011 incidence (M.equator_mark k true false b) (M.equator_mark k false true (negb b)).
Let enlarge:=Z.acts h b k z.
Let sequential:=ltac:(
 let et:=type of enlarge in lazymatch et with _ = ?dest =>
 let t:=eval cbv beta zeta delta [Z.angular] in dest in
 lazymatch t with (@R.equivalent ?aa ?tt ?vv ?ww ?ss ?f0 ?g0 ?c0 ?d0 ?i ?j ?zz) @ ?last =>
 let factors:=constr:(@S.reads H aa tt vv ww f0 g0 ss (X.initial h b) c0 d0 i j zz) in
   exact (whiskerL relabel (enlarge @ whiskerR factors last)) end end).
Let marks:=ltac:(
 let ty:=type of sequential in
 lazymatch ty with _ = (?incident @ ((?seq @ ap _ (@S.adjustments _ _ _ _ _ ?f0 ?g0 ?c0 ?d0 ?i ?j)) @ (@Z.G.four _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?du ?dd ?dl ?dr))) =>
   let a:=eval cbv beta zeta delta [S.adjustments] in (S.adjustments c0 d0 i j) in
   let rr:=eval cbv beta zeta delta [relabel] in incident in
   lazymatch rr with ap011 ?edges ?ml ?mr =>
   lazymatch a with S.four ?bu ?bd ?bl ?br =>
      exact (N.combine f0 g0 _ _ _ _ _ _ _ _ _ _ ml mr bu bd bl br du dd dl dr z)
   end end end).
Definition result:=ltac:(let t:=type of marks in lazymatch t with _ = ?out=>exact out end).
Definition reads:ltac:(let t:=type of sequential in lazymatch t with @paths ?ty ?lhs _ =>exact (@paths ty lhs result) end).
Proof. exact (sequential @ marks). Defined.
End Cone.
End CDNormalizerRawEquator.
