Require CDCarrierDoubleRead CDCarrierEquatorialCaps CDNormalizerSquareInterchange.
(** The four explicit angular faces of the equatorial disk and sphere charts. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.
Require CDNormalizerPoleChart CDNormalizerAngularSlide CDNormalizerUnitFaces CDNormalizerCircleCapImage.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerNormalizedChart.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Section Chart.
Universe j. Constraint Set < j.
Context (h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
 (hh:forall i,h(joinl i)=zigzag (negb i) i i).
Context {V:Type@{Set}}(f:Q->V)(edge:forall i b:Bool,f(joinl i)=f(joinr b))
 (beta:forall i b,ap f (jglue i b)=edge i b).
Let leg i j b:=edge i b @ (edge j b)^.
Let axis:=CDNormalizerPoleChart.CDNormalizerPoleChart.axis f edge beta.
Definition source (b:Bool):=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.edges (h(joinl true))^ (h(joinl false))^
 (zigzag true false b) (zigzag false true (negb b)).
Definition normalized (b:Bool):=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.edges (zigzag true false true) (zigzag true false false)^
 (zigzag true false b) (zigzag true false (negb b))^.
Definition target (b:Bool):=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.edges (ap f (h(joinl true)))^ (ap f (h(joinl false)))^
 (leg true false b) (leg false true (negb b)).
Definition normalized_target (b:Bool):=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.edges (leg true false true) (leg true false false)^
 (leg true false b) (leg true false (negb b))^.
Definition source_shift b:CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.frame (source b) (normalized b):=
 ((CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.north h hh,CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.south h hh),(1,CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.rim (negb b))).
Definition shift b:CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.frame (target b) (normalized_target b):=
 ((CDNormalizerPoleChart.CDNormalizerPoleChart.poleN h hh f edge beta,CDNormalizerPoleChart.CDNormalizerPoleChart.poleS h hh f edge beta),(1,CDNormalizerPoleChart.CDNormalizerPoleChart.mirror f edge (negb b))).
Definition raw_marks b:CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.frame (CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.boundary_map f (source b)) (target b):=
 ((CDCarrierDoubleRead.CDCarrierDoubleRead.vmark f (idpath (ap f (h(joinl true)))),CDCarrierDoubleRead.CDCarrierDoubleRead.vmark f (idpath (ap f (h(joinl false))))),
  (axis true false b,axis false true (negb b))).
Definition upper_marks b:CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.frame (CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.boundary_map f (normalized b)) (normalized_target b):=
 ((axis true false true,CDCarrierDoubleRead.CDCarrierDoubleRead.vmark f (axis true false false)),
  (axis true false b,CDCarrierDoubleRead.CDCarrierDoubleRead.vmark f (axis true false (negb b)))).
Definition faces b:CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.face f (source_shift b) (shift b) (raw_marks b) (upper_marks b):=
 CDNormalizerAngularSlide.CDNormalizerAngularSlide.marks (CDNormalizerPoleChart.CDNormalizerPoleChart.nmark h hh f edge beta) (CDNormalizerPoleChart.CDNormalizerPoleChart.smark h hh f edge beta)
    (CDNormalizerUnitFaces.CDNormalizerUnitFaces.idle (axis true false b)) (CDNormalizerPoleChart.CDNormalizerPoleChart.rmark f edge beta (negb b)).
Definition first_slide b (z:CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.fill (source b)):
 CDNormalizerPoleChart.CDNormalizerPoleChart.present h hh f edge beta b z =
 CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.slide f (source_shift b) (shift b) (raw_marks b) (upper_marks b) (faces b) z.
Proof.
 unfold CDNormalizerPoleChart.CDNormalizerPoleChart.present.
 lazymatch goal with |- CDNormalizerAngularRebase.CDNormalizerAngularRebase.image
  ?f0 ?u ?v ?t ?i ?j0 ?k ?m ?l ?r ?s ?last0 ?q ?last1 ?n ?bt ?hi ?hj ?hm ?cell ?out ?g = _ =>
  refine (CDNormalizerAngularSlide.CDNormalizerAngularSlide.as_slide f0 u v t i j0 k m l r s q n bt hi hj hm cell out g @ concat_p1 _ @ _) end.
 refine (ap (fun a=>CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.slide f (source_shift b) (shift b) (raw_marks b) (upper_marks b) a z) _).
 unfold CDNormalizerAngularSlide.CDNormalizerAngularSlide.components,faces.
 refine (ap (fun d=>CDNormalizerAngularSlide.CDNormalizerAngularSlide.marks _ _ _ d) _).
 apply CDNormalizerUnitFaces.CDNormalizerUnitFaces.recovers.
Defined.
End Chart.
End CDNormalizerNormalizedChart.

