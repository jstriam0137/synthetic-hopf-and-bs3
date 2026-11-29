(** The two angularly normalized readings of an equatorial cap. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin Homotopy.Suspension Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require CDCarrierEquatorialImage CDNormalizerPoleChart CDNormalizerCarrierImage CDNormalizerPoleCapTransport.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCircleCapImage.
Local Notation circle_square:=CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.read.
Local Notation disk_chart:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.disk_chart.
Local Notation final_chart:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.final_chart.
Local Notation initial:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.initial.
Local Notation common_shape:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.common_shape.
Local Notation observe:=CDCarrierDoubleRead.CDCarrierDoubleRead.observe.
Local Notation reads:=CDCarrierDoubleRead.CDCarrierDoubleRead.reads.
Local Notation present:=CDNormalizerPoleChart.CDNormalizerPoleChart.present.
Local Notation axis:=CDNormalizerPoleChart.CDNormalizerPoleChart.axis.
Local Notation poleN:=CDNormalizerPoleChart.CDNormalizerPoleChart.poleN.
Local Notation poleS:=CDNormalizerPoleChart.CDNormalizerPoleChart.poleS.
Local Notation mirror:=CDNormalizerPoleChart.CDNormalizerPoleChart.mirror.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation K:=(Join@{Set Set Set} Bool Unit).
Local Notation T:=(Susp@{Set} Unit).
Local Notation core:=(@joinl Q Unit).
Local Notation plane:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool).
Local Notation local_edge:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge.
Local Notation local_beta:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta.
Local Notation plane_beta:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool).
Local Notation raw:=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.raw.
Local Notation section:=CDNormalizerCarrierImage.CDNormalizerCarrierImage.section.
Local Definition le (i b:Bool):=local_edge Bool i (@joinl Bool Unit b).
Local Definition lb (i b:Bool):=(local_beta Bool i b)^.
Local Definition pe (i b:Bool):=jglue i (@joinl Bool Bool b).
Definition disk_axis:=axis core le lb.
Definition sphere_axis:=axis plane pe plane_beta.
Section Poles.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
  (hh:forall i,h(joinl i)=zigzag (negb i) i i).
Definition circle (b:Bool):=circle_square h hh b.
Let z (b:Bool):=observe (common_shape h b) true false (initial h b).
Let project {V:Type@{Set}}(f:Q->V)(edge:forall i b:Bool,f(joinl i)=f(joinr b))
  (be:forall i b,ap f (jglue i b)=edge i b)(b:Bool):=
  map_oriented_square f (axis f edge be true false true) (axis f edge be true false false)
    (axis f edge be true false b) (axis f edge be true false (negb b)) (circle b).
Definition in_disk (b:Bool):=project core le lb b.
Definition in_sphere (b:Bool):=project plane pe plane_beta b.
Definition disk_read (b:Bool):=present h hh core le lb b (z b) @
  ap (sq_GGGG (poleN h hh core le lb) (poleS h hh core le lb) 1 (mirror core le (negb b)))
    (reads (disk_chart h b) true false (initial h b)).
Definition sphere_read (b:Bool):in_sphere b=raw h hh (joinl b):=
  present h hh plane pe plane_beta b (z b) @
  ap (sq_GGGG (poleN h hh plane pe plane_beta) (poleS h hh plane pe plane_beta) 1 (mirror plane pe (negb b)))
    (reads (final_chart h b) true false (initial h b)).
Definition common_north:raw h hh (joinl true)=sq_path 1:=
  (sphere_read true)^ @
    (ap (map_oriented_square plane (sphere_axis true false true) (sphere_axis true false false)
      (sphere_axis true false true) (sphere_axis true false false))
       (CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.at_north h hh) @
     map_vertical_cap plane (sphere_axis true false true) (sphere_axis true false false)).
Definition common_south:raw h hh (joinl false)=sq_path (concat_pV _ @ (concat_pV _)^):=
  (sphere_read false)^ @
    (ap (map_oriented_square plane (sphere_axis true false true) (sphere_axis true false false)
      (sphere_axis true false false) (sphere_axis true false true))
       (CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.at_south h hh) @
     map_horizontal_cap plane (sphere_axis true false true) (sphere_axis true false false)).
Local Definition unit_mark {V:Type}{a b c d:V}{l l':a=b}{r r':c=d}{p:a=c}{q q':b=d}
  (j:l=l')(k:r=r')(m:q=q')(w:PathSquare l r p q):
  sq_GGGG j k 1 m w=sq_GGGG j k 1 (m@1) w:=
  ap (fun e=>sq_GGGG j k 1 e w) (concat_p1 m)^.
Definition disk_north:in_disk true=section h hh North:=
  disk_read true @ unit_mark _ _ _ _.
Definition disk_south:in_disk false=section h hh South:=
  disk_read false @ unit_mark _ _ _ _.
End Poles.
End CDNormalizerCircleCapImage.
