Require CDCarrierDoubleRead CDCarrierEquatorialImage CDNormalizerCarrierMarkings CDNormalizerCarrierRead CDNormalizerProjectiveSweep.
(** The actual hemisphere reading, evaluated on its equatorial
    column, factors through the common equatorial drawing. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.
Require CDNormalizerRawEquator CDNormalizerCarrierPoleMarks.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerRawColumn.
Definition natural {X Y:Type}(p q:X->Y)(u:forall i,p i=q i)
  {x y:X}(a:x=y){z t w:Y}(d:q y=z)(b:z=t)(v:q x=w)(m:w=t)
  (law:(ap q a@d)@b=v@m):
  ap p a @ (u y @ (d@b)) = (u x@v) @m.
Proof. destruct a. cbn [ap] in *. rewrite !concat_1p in *. rewrite concat_pp_p. exact (whiskerL _ law). Defined.
Section Pole.
Universe j. Constraint Set < j.
Context `{Funext}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)(k b:Bool).
Let sh:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.common_shape@{j} h b.
Let core:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.disk_chart@{j j} h b. Let exterior:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.read_chart@{j j} h b k.
Let v:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.initial@{j j} h b. Let z:=CDCarrierDoubleRead.CDCarrierDoubleRead.observe@{Set Set Set} sh true false v.
Let e:=CDNormalizerRawEquator.CDNormalizerRawEquator.D.read_map@{j j j j} Bool Bool k.
Definition pushed (u:CDCarrierDoubleRead.CDCarrierDoubleRead.observation (CDCarrierDoubleRead.CDCarrierDoubleRead.target core) true false):=
  sq_GGGG (CDCarrierDoubleRead.CDCarrierDoubleRead.vmark e (CDCarrierDoubleRead.CDCarrierDoubleRead.betaL exterior true)) (CDCarrierDoubleRead.CDCarrierDoubleRead.vmark e (CDCarrierDoubleRead.CDCarrierDoubleRead.betaL exterior false))
    (CDNormalizerCarrierRead.CDNormalizerCarrierRead.mark@{j j j j j j Set Set} k true false (joinl b)) (CDNormalizerCarrierRead.CDNormalizerCarrierRead.mark@{j j j j j j Set Set} k false true (joinl (negb b))) (sq_ap e u).
Let changed (u:CDCarrierDoubleRead.CDCarrierDoubleRead.observation (CDCarrierDoubleRead.CDCarrierDoubleRead.target core) true false):pushed u=CDCarrierDoubleRead.CDCarrierDoubleRead.push@{Set Set Set} exterior true false u:=
  ap011 (fun r s=>sq_GGGG (CDCarrierDoubleRead.CDCarrierDoubleRead.vmark e (CDCarrierDoubleRead.CDCarrierDoubleRead.betaL exterior true)) (CDCarrierDoubleRead.CDCarrierDoubleRead.vmark e (CDCarrierDoubleRead.CDCarrierDoubleRead.betaL exterior false)) r s (sq_ap e u))
    (CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.equator_mark@{j j j j j Set Set} k true false b) (CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.equator_mark@{j j j j j Set Set} k false true (negb b)).
Let comparison:=CDCarrierEquatorialImage.CDCarrierEquatorialImage.commute@{j j j j j j j} h b k.
Let middle:=ltac:(let t:=type of comparison in
  lazymatch t with ((ap ?q ?a @ ?d) @ ?j) = (?raw @ ?direct) =>
    exact (natural pushed q changed a d j raw direct comparison) end).
Let pole:=CDNormalizerCarrierPoleMarks.CDNormalizerCarrierPoleMarks.at_pole@{j Set Set Set Set} h k b.
Let first:=ltac:(let t:=type of middle in lazymatch t with (?a @ _) = _ => exact (whiskerL a pole) end).
Let last:=ltac:(let t:=type of middle in lazymatch t with _ = (_ @ ?g) =>
    exact (whiskerR (CDNormalizerRawEquator.CDNormalizerRawEquator.reads@{j j j j j j j Set Set Set Set} h k b z) g) end).
Local Opaque CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.equator_mark CDCarrierDoubleRead.CDCarrierDoubleRead.reads CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.S.equatorial_image CDNormalizerCarrierRead.CDNormalizerCarrierRead.reads.
Definition reads:ltac:(let t:=type of first in let u:=type of last in
  lazymatch t with @paths ?s ?lhs _=>lazymatch u with _ = ?rhs =>exact (@paths s lhs rhs) end end).
Proof. exact ((first @ middle) @ last). Defined.
End Pole.
End CDNormalizerRawColumn.
