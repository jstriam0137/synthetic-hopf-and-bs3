(** The actual physical reading at each pole, with the pure equatorial
    square and its four boundary markings. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
Require CDNormalizerPhysicalSlide CDNormalizerFixedPoles CDNormalizerCircleCapImage.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerHemisphereSlides.
Local Notation physical:=CDNormalizerCarrierImage.CDNormalizerCarrierImage.image.
Local Notation read0:=CDNormalizerAngularRebase.CDNormalizerAngularRebase.image.
Local Notation pure:=CDNormalizerPhysicalSlide.CDNormalizerPhysicalSlide.from_physical.
Local Notation unit_mark:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.unit_mark.
Local Notation north_fixed:=CDNormalizerFixedPoles.CDNormalizerFixedPoles.north.
Local Notation south_fixed:=CDNormalizerFixedPoles.CDNormalizerFixedPoles.south.
Local Ltac at_pole input certificate:=
  let t:=eval cbv beta zeta delta [physical] in input in
  let cert:=type of certificate in lazymatch cert with _ = (ap _ (concat_p1 ?pivot) @ ?rim) =>
  lazymatch t with read0 ?f ?u ?v ?dt ?i ?j ?kk ?m ?l ?r ?s ?p ?q ?last ?n ?bt ?hi ?hj ?hm ?cell ?out ?g =>
    let prf:=constr:(pure f u v pivot dt (concat_p1 pivot) i j kk m l r s q n bt hi hj hm rim certificate cell out g) in
    let ty:=type of prf in lazymatch ty with @paths ?w (ap ?G _ @ _) ?rhs =>
      exact (prf:@paths w (ap G (unit_mark u v pivot cell) @ input) rhs) end end end.
Section Poles.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
 (hh:forall i,h(joinl i)=zigzag (negb i) i i)(k:Sphere@{Set} 0).
Definition north:=ltac:(at_pole (physical h hh k North) (north_fixed k)).
Definition south:=ltac:(at_pole (physical h hh k South) (south_fixed k)).
End Poles.
End CDNormalizerHemisphereSlides.
