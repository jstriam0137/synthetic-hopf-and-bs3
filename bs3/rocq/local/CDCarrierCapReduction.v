(** Reduce both cap cubes for the signed cone to their pure four-edge
    interchange.  All three geometric slide conversions and the unmarked
    equatorial column are used at the same pole. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Spaces.Spheres.
Require CDNormalizerRawColumn CDNormalizerEquatorSlides CDNormalizerUpperPoles
  CDNormalizerHemisphereSlides CDNormalizerCapPasting CDNormalizerConeCapCriterion
  CDCarrierAxisComposition.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierCapReduction.
Local Notation assemble:=CDNormalizerCapPasting.CDNormalizerCapPasting.at_pole.
Local Notation first:=CDNormalizerEquatorSlides.CDNormalizerEquatorSlides.first.
Local Notation direct:=CDNormalizerEquatorSlides.CDNormalizerEquatorSlides.direct.
Local Notation column:=CDNormalizerRawColumn.CDNormalizerRawColumn.reads.
Local Notation north_image:=CDNormalizerHemisphereSlides.CDNormalizerHemisphereSlides.north.
Local Notation south_image:=CDNormalizerHemisphereSlides.CDNormalizerHemisphereSlides.south.
Local Notation north_upper:=CDNormalizerUpperPoles.CDNormalizerUpperPoles.north.
Local Notation south_upper:=CDNormalizerUpperPoles.CDNormalizerUpperPoles.south.
Local Notation north_cube:=CDNormalizerConeCapCriterion.CDNormalizerConeCapCriterion.north_cube.
Local Notation south_cube:=CDNormalizerConeCapCriterion.CDNormalizerConeCapCriterion.south_cube.
Local Notation signed:=CDCarrierAxisComposition.CDCarrierAxisComposition.signed_axis.
Local Ltac close_pole front last outside top_column raw_column :=
 let tf:=type of front in let td:=type of last in
 let tp:=type of outside in let tu:=type of top_column in let tc:=type of raw_column in
 lazymatch tf with ?disk = ?a @ ap ?v ?s =>
 lazymatch td with ?sphere = ?d @ ap ?w ?r =>
 lazymatch tp with ap ?G ?unit @ ?image = ?external ?cell @ ap _ ?t =>
 lazymatch tu with ?upper = ?top =>
 lazymatch tc with ap ?g _ @ _ = ?raw @ _ =>
 let argument:=constr:(assemble@{Set Set Set Set} g G v w s t r disk sphere unit image raw upper raw_column
    external a d raw top) in
 let ty:=type of argument in lazymatch ty with forall (_:?condition), _ =>
 exact (fun proof:condition=>argument proof 1 top_column^ front last outside)
 end end end end end end.
Section Cone.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
 (hh:forall i,h(joinl i)=zigzag (negb i) i i)(k:Sphere@{Set} 0).
Let K:=S0_to_Bool@{Set Set} k.
Let alpha:=signed@{j j j j Set Set} K true false true.
Let beta:=signed@{j j j j Set Set} K true false false.
Definition from_north:=ltac:(close_pole (first@{j j} h hh true) (direct@{j j Set Set} h hh true)
  (north_image@{j Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set j Set j Set Set Set j} h hh k) (north_upper@{j Set Set} h hh k) (column@{j} h K true)).
Definition from_south:=ltac:(close_pole (first@{j j} h hh false) (direct@{j j Set Set} h hh false)
  (south_image@{j Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set j Set j Set Set Set j} h hh k) (south_upper@{j Set Set} h hh k) (column@{j} h K false)).
Definition north_marks:=ltac:(let t:=type of from_north in lazymatch t with forall (_:?v), _=>exact v end).
Definition south_marks:=ltac:(let t:=type of from_south in lazymatch t with forall (_:?v), _=>exact v end).
Definition north (m:north_marks):north_cube@{j} h hh k alpha beta:=from_north m.
Definition south (m:south_marks):south_cube@{j} h hh k alpha beta:=from_south m.
End Cone.
End CDCarrierCapReduction.
