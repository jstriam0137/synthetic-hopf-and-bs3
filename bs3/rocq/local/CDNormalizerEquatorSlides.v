Require CDNormalizerCircleCapImage CDNormalizerPoleChart.
(** Identify the complete disk and sphere readings with their marked
    square slides, including the computation on the unmarked column. *)
From HoTT Require Import Basics Types Homotopy.Join.
Require CDNormalizerNormalizedChart.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerEquatorSlides.
Local Ltac chart_slide input :=
  let e:=eval cbv beta zeta delta [CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.disk_read CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.sphere_read] in input in
  lazymatch e with CDNormalizerPoleChart.CDNormalizerPoleChart.present ?h ?hh ?f ?edge ?beta ?b ?z @ ?rest =>
    let s:=constr:(CDNormalizerNormalizedChart.CDNormalizerNormalizedChart.first_slide h hh f edge beta b z) in
    let t:=type of s in lazymatch t with ?lhs = ?rhs =>
    exact (whiskerR s rest : input = rhs @ rest) end end.
Section Poles.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
 (hh:forall i,h(joinl i)=zigzag (negb i) i i).
Definition first b:=ltac:(chart_slide (CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.disk_read h hh b)).
Definition direct b:=ltac:(chart_slide (CDNormalizerCircleCapImage.CDNormalizerCircleCapImage.sphere_read h hh b)).
End Poles.
End CDNormalizerEquatorSlides.
