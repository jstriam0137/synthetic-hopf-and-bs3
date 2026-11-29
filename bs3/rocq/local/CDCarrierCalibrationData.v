(** The four boundary comparisons at a pole, in the frames used by the circle, cone and sphere. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
Require CDNormalizerNormalizedChart CDNormalizerHemisphereSlides CDNormalizerRawEquator CDNormalizerOrientedAdjustments
 CDNormalizerCalibratedFrame CDCarrierNorthFace CDCarrierSouthFace CDNormalizerEdgeFlip CDNormalizerUnitFaces.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierCalibrationData.
Local Notation raw_result:=CDNormalizerRawEquator.CDNormalizerRawEquator.result.
Local Notation north_slide:=CDNormalizerHemisphereSlides.CDNormalizerHemisphereSlides.north.
Local Notation south_slide:=CDNormalizerHemisphereSlides.CDNormalizerHemisphereSlides.south.
Local Notation faces:=CDNormalizerNormalizedChart.CDNormalizerNormalizedChart.faces.
Local Notation slide:=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.slide.
Local Notation face:=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.face.
Local Notation compose_faces:=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.compose_face.
Local Notation change:=CDNormalizerChangedInterchange.CDNormalizerChangedInterchange.change_face.
Local Notation axis:=CDCarrierAxisComposition.CDCarrierAxisComposition.signed_axis.
Local Notation disk:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.disk_axis.
Local Notation vert:=CDNormalizerOrientedAdjustments.CDNormalizerOrientedAdjustments.vertical_marks.
Local Notation horiz:=CDNormalizerOrientedAdjustments.CDNormalizerOrientedAdjustments.horizontal_marks.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation c:=(@joinl Q Unit).
Local Notation plane:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool).
Local Notation le:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.le.
Local Notation lb:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.lb.
Local Notation pe:=CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.pe.
Local Notation pb:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool).
Local Notation emb:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.read_map Bool Bool).
Local Notation rm:=CDNormalizerCarrierRead.CDNormalizerCarrierRead.mark.
Local Notation obs:=CDCarrierDoubleRead.CDCarrierDoubleRead.observe.
Local Notation source:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.common_shape.
Local Notation initial:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.initial.
Section Poles.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
 (hh:forall i,h(joinl i)=zigzag (negb i) i i)(k:Sphere@{Set} 0).
Let sk:=S0_to_Bool k.
Let z (b:Bool):=obs (source h b) true false (initial h b).
Definition raw (b:Bool):=ltac:(let w:=constr:(raw_result h sk b (z b)) in
 let t:=eval cbv beta iota zeta delta [raw_result] in w in lazymatch t with _ @ ap _ ?p=>exact p end).
Definition upperN:=vert c (emb sk) (zigzag true false true) (zigzag true false false)
 (disk true false true)(disk true false false) (rm sk true false (joinl true)) (rm sk true false (joinl false))
 (axis sk true false true) (axis sk true false false).
Definition upperS:=horiz c (emb sk) (zigzag true false true) (zigzag true false false)
 (disk true false true)(disk true false false) (rm sk true false (joinl true)) (rm sk true false (joinl false))
 (axis sk true false true) (axis sk true false false).
Local Ltac at_pole b phys up :=
 let src:=constr:(faces h hh c le lb b) in let dst:=constr:(faces h hh plane pe pb b) in
 let ts:=type of src in let tp:=type of phys in
 lazymatch ts with @face ?A ?B ?f ?x ?y ?z' ?p ?sa ?sb ?ta ?tb ?u ?v ?i ?i' =>
  lazymatch tp with _ = @slide _ ?C ?g _ _ _ _ _ _ ?ya ?yb _ ?w ?j0 ?j1 ?H _ @ _ =>
   let cp:=constr:(@compose_faces A B C f g x y z' p sa sb ta tb ya yb u v w i i' j0 j1 src H) in
   exact (@change A C (fun zz=>g(f zz)) x y z' p sa sb ya yb u w _ _ _ _ (raw b) up cp = dst) end end.
Definition north:=ltac:(let pp:=constr:(north_slide h hh k) in at_pole true pp upperN).
Definition south:=ltac:(let pp:=constr:(south_slide h hh k) in at_pole false pp upperS).
End Poles.
End CDCarrierCalibrationData.
