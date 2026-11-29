(** The three changes of charts in the actual equatorial restriction,
    read at the two signed poles. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin.
Require CDCarrierEquatorialImage CDCarrierAngularChanges.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierEquatorialAngles.
Module X:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.
Module G:=CDCarrierAngularChanges.CDCarrierAngularChanges.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Section Exact.
Context `{Funext}(h:functor_join negb negb==idmap)(b k:Bool).
Context (w:observation (X.common_shape h b) true false).
Definition computation:=ltac:(
 let t:=eval cbv beta zeta delta [X.action] in (X.action h b k w) in
 lazymatch t with ?fst @ (?chg ?F (path_forall ?la ?lb ?lr) (path_forall ?pa ?pb ?pr) (path_forall ?qa ?qb ?qr)) =>
 let tchart:=constr:(X.final_chart h b) in
 let s:=constr:(X.common_shape h b) in
 let z:=constr:(@G.pointwise _ _ _ s (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool)
    (edgeL tchart) (edgeP tchart) (edgeQ tchart) la lb pa pb qa qb true false w H lr pr qr) in
 exact (whiskerL fst z)
 end).
Definition angular:=ltac:(let t:=type of computation in lazymatch t with _ = ?x=>exact x end).
Definition acts:X.action h b k w=angular:=computation.
End Exact.
End CDCarrierEquatorialAngles.
