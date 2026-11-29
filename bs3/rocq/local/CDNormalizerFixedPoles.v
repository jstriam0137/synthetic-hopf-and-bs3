(** At both poles of the closed hemisphere, the index homotopies in its
    reflected edge reduce to units.  This calculation retains their
    actual paths in the normalized boundary square. *)
From HoTT Require Import Basics Types Homotopy.Join Homotopy.Suspension Spaces.Spheres.
Require CDCarrierFixedRim CDNormalizerCarrierMarkings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerFixedPoles.
Local Notation last:=CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.carries_last.
Local Notation moving:=CDNormalizerCarrierAngles.CDNormalizerCarrierAngles.moving.
Local Notation fixed:=CDCarrierFixedRim.CDCarrierFixedRim.fixed.
Local Ltac at_pole input:=
 let t:=eval cbv beta zeta delta [last] in input in
 lazymatch t with (@moving ?ii ?jj ?xx ?yy ?t ?f ?x ?z ?a ?b ?u ?v ?sw ?sw' ?e ?d ?w ?i ?j ?p) @ _ =>
   let eqn0:=constr:(@fixed ii jj xx yy t f x z a b u v sw sw' e d w i) in
   let ty:=type of eqn0 in lazymatch ty with @paths ?s (_ @ ?strip) ?canonical =>
     exact (eqn0:@paths s (input @ strip) canonical) end end.
Definition north `{Univalence}(k:Sphere@{Set} 0):=ltac:(at_pole (last k North)).
Definition south `{Univalence}(k:Sphere@{Set} 0):=ltac:(at_pole (last k South)).
End CDNormalizerFixedPoles.
