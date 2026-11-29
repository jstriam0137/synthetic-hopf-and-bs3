(** An equality of the four component changes gives the actual interchange at a pole. *)
From HoTT Require Import Basics Types Homotopy.Join Spaces.Spheres.
Require CDCarrierCalibrationData CDNormalizerEquatorSlides CDNormalizerChangedInterchange.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierCapInterchange.
Local Notation cn:=CDCarrierCalibrationData.CDCarrierCalibrationData.north.
Local Notation cs:=CDCarrierCalibrationData.CDCarrierCalibrationData.south.
Local Notation changed:=CDNormalizerChangedInterchange.CDNormalizerChangedInterchange.change_face.
Local Notation paste:=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.compose_face.
Local Notation interchange:=CDNormalizerChangedInterchange.CDNormalizerChangedInterchange.computed.
Local Notation slide:=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.slide.
Local Notation reads:=CDNormalizerEquatorSlides.CDNormalizerEquatorSlides.first.
Local Ltac boundary_computation proof section_read :=
 let ty:=type of proof in let unfolded:=eval cbv beta zeta delta [cn cs] in ty in
 let tr:=type of section_read in
 lazymatch tr with _ = (slide _ _ _ _ _ _ ?z) @ _ =>
 lazymatch unfolded with changed _ _ _ ?p ?q ?assembly = ?direct =>
 lazymatch assembly with @paste ?T ?V ?W ?f ?g ?a ?b ?c ?d ?sx ?sx1 ?sy ?sy1 ?sz ?sz1
  ?u ?v ?w ?i ?i' ?j ?j' ?first ?second =>
  let tfinal:=type of direct in
  lazymatch tfinal with @CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.face
    _ _ _ _ _ _ _ _ _ _ _ _ _ ?direct0 ?direct1 =>
  exact (@interchange T V W f g a b c d sx sx1 sy sy1 sz sz1 u v w i i' j j'
          first second direct0 direct1 p q direct proof z) end
 end end end.
Section Poles.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
 (hh:forall i,h(joinl i)=zigzag (negb i) i i)(k:Sphere@{Set} 0).
Definition north (p:cn h hh k):=ltac:(boundary_computation p (reads@{j j} h hh true)).
Definition south (p:cs h hh k):=ltac:(boundary_computation p (reads@{j j} h hh false)).
End Poles.
End CDCarrierCapInterchange.
