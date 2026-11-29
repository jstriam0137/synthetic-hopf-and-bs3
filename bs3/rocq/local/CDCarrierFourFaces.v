(** The angular face specified by the two-stage cone chart agrees at
    all four edges with the directly read face. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
Require CDCarrierCalibrationData CDNormalizerCalibratedFrame CDCarrierAngularChanges CDCarrierNorthFace CDCarrierSouthFace
 CDNormalizerUnitFaces CDNormalizerEdgeFlip CDNormalizerFlipAxis.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierFourFaces.
Module D:=CDCarrierCalibrationData.CDCarrierCalibrationData.
Local Notation comp:=CDNormalizerSquareInterchange.CDNormalizerSquareInterchange.compose_face.
Local Notation change:=CDNormalizerChangedInterchange.CDNormalizerChangedInterchange.change_face.
Local Notation align:=CDCarrierFaceInversion.CDCarrierFaceInversion.align.
Local Notation mk:=CDCarrierAngularChanges.CDCarrierAngularChanges.four.
Local Notation comp1:=CDNormalizerCalibratedFrame.CDNormalizerCalibratedFrame.component1.
Local Notation comp2:=CDNormalizerCalibratedFrame.CDNormalizerCalibratedFrame.component2.
Local Notation comp3:=CDNormalizerCalibratedFrame.CDNormalizerCalibratedFrame.component3.
Local Notation comp4:=CDNormalizerCalibratedFrame.CDNormalizerCalibratedFrame.component4.
Local Notation pr1':=CDNormalizerCalibratedFrame.CDNormalizerCalibratedFrame.proj1.
Local Notation pr2':=CDNormalizerCalibratedFrame.CDNormalizerCalibratedFrame.proj2.
Local Notation pr3':=CDNormalizerCalibratedFrame.CDNormalizerCalibratedFrame.proj3.
Local Notation pr4':=CDNormalizerCalibratedFrame.CDNormalizerCalibratedFrame.proj4.
Local Notation all_four:=CDNormalizerCalibratedFrame.CDNormalizerCalibratedFrame.four_equal.
Local Notation faces:=CDNormalizerNormalizedChart.CDNormalizerNormalizedChart.faces.
Local Notation vm:=CDNormalizerOrientedAdjustments.CDNormalizerOrientedAdjustments.vertical_marks.
Local Notation hm:=CDNormalizerOrientedAdjustments.CDNormalizerOrientedAdjustments.horizontal_marks.
Local Notation nproof:=CDCarrierNorthFace.CDCarrierNorthFace.marked.
Local Notation sproof:=CDCarrierSouthFace.CDCarrierSouthFace.marked.
Local Notation approx:=CDNormalizerUnitFaces.CDNormalizerUnitFaces.unchanged.
Local Notation flip:=CDNormalizerEdgeFlip.CDNormalizerEdgeFlip.turn.
Local Definition relocate {A B C E T:Type}(F:A->B->C->E->T){x x':A}{y y':B}{z z':C}{t t':E}{r r':T}
 (cx:x=x')(cy:y=y')(cz:z=z')(ct:t=t')(cr:r=r')(w:F x' y' z' t'=r'):F x y z t=r:=
 mk F cx cy cz ct @ w @ cr^.
Local Ltac projection pr inp :=
 let t:=eval cbv beta zeta iota delta [D.raw D.upperN D.upperS vm hm faces] in inp in
 lazymatch t with ?head ?a ?b ?c ?d=>constr:(@pr _ _ _ _ _ _ _ _ _ _ _ _ a b c d) end.
Local Ltac convert pr :=
 lazymatch goal with |- align ?f ?g ?j ?l ?r ?ll ?rr ?u ?v (ap _ ?raw) (ap _ ?upper) ?ja ?jb (ap _ ?one) (ap _ ?two) = ap _ ?direct =>
 let er:=projection pr raw in let eu:=projection pr upper in
 let e1:=projection pr one in let e2:=projection pr two in let ed:=projection pr direct in
 let F:=constr:(fun la lb cc dd=>align f g j l r ll rr u v la lb ja jb cc dd) in
 idtac "constructing common scalar"; refine (relocate F er eu e1 e2 ed _)
 end.
Local Ltac unchanged :=
 lazymatch goal with |- @align ?X ?Y ?Z ?f ?g ?x ?y ?p _ _ ?p' _ ?p'' _ ?l _ ?ll _ ?u _ ?lc _ _ _ _ _ = _ =>
  exact (@approx X Y Z f g x y p p' p'' l ll u lc) end.
Local Ltac use_north nv tr :=
 lazymatch goal with |- align ?f ?g ?j ?l ?r ?ll ?rr ?u ?v ?left ?right ?ja ?jb ?a ?b = ?out =>
  refine (ap (fun p=>align f g j l r ll rr u v left p ja jb a b) tr^ @ nv) end.
Local Ltac use_rim fv tl tr :=
 lazymatch goal with |- align ?f ?g ?j ?l ?r ?ll ?rr ?u ?v ?left (?vc @ ap ?fn ?axis) ?ja ?jb ?a ?b = ?out =>
  let fixed:=constr:(ap (fun p=>vc @ ap fn p) tr^) in
  refine (ap011 (fun pl pr=>align f g j l r ll rr u v pl pr ja jb a b) tl^ fixed @ fv)
 end.
Local Ltac certify h hh k b nv sv fv tn fl fr :=
 lazymatch goal with |- @change _ _ _ _ _ _ _ _ _ _ _ ?u ?w _ _ _ _ ?raw ?upper
  (@comp ?T ?V ?W ?f ?g ?a ?c ?d ?e ?s ?s' ?t ?t' ?y ?y' _ ?v _ ?i ?i' ?j ?j' ?first ?second) = ?direct =>
 let start law pr := idtac "starting scalar" law;
   let left:=constr:(@law T V W f g a c d e s s' t t' y y' u v w i i' j j' first second _ _ raw upper) in
   refine (left @ _); idtac "obtained projection"; convert pr; idtac "resolved markings" in
 idtac "building product"; refine (all_four _ _ _ _ _ _);
 [start comp1 pr1'; use_north nv tn | start comp2 pr2'; exact sv |
  start comp3 pr3'; unchanged | start comp4 pr4'; use_rim fv fl fr]
 end.
Section Hemisphere.
Universe j. Constraint Set < j.
Context `{Univalence}(h:functor_join@{Set Set Set Set Set Set j} negb negb==idmap)
 (hh:forall i,h(joinl i)=zigzag (negb i) i i)(k:Sphere@{Set} 0).
Definition north:D.north@{j Set j Set Set Set Set Set Set j Set Set Set Set Set Set} h hh k.
Proof. unfold D.north. let idx:=constr:(S0_to_Bool k) in
 let nv:=constr:(CDCarrierNorthFace.CDCarrierNorthFace.marked@{j Set Set Set Set Set Set} h hh idx) in
 let sv:=constr:(CDCarrierSouthFace.CDCarrierSouthFace.marked@{j j Set Set j Set Set} h hh idx) in
 let fv:=constr:(CDNormalizerEdgeFlip.CDNormalizerEdgeFlip.turn@{j j} idx true false (negb true)) in
 let tn:=constr:(CDNormalizerFlipAxis.CDNormalizerFlipAxis.to_signed@{j} idx true false true) in
 let fl:=constr:(CDNormalizerFlipAxis.CDNormalizerFlipAxis.to_signed@{j} idx false true (negb true)) in
 let fr:=constr:(CDNormalizerFlipAxis.CDNormalizerFlipAxis.to_signed@{j} idx true false (negb true)) in
 certify h hh idx true nv sv fv tn fl fr. Defined.
Definition south:D.south@{j Set j Set Set Set Set Set Set j Set Set Set Set Set Set} h hh k.
Proof. unfold D.south. let idx:=constr:(S0_to_Bool k) in
 let nv:=constr:(CDCarrierNorthFace.CDCarrierNorthFace.marked@{j Set Set Set Set Set Set} h hh idx) in
 let sv:=constr:(CDCarrierSouthFace.CDCarrierSouthFace.marked@{j j Set Set j Set Set} h hh idx) in
 let fv:=constr:(CDNormalizerEdgeFlip.CDNormalizerEdgeFlip.turn@{j j} idx true false (negb false)) in
 let tn:=constr:(CDNormalizerFlipAxis.CDNormalizerFlipAxis.to_signed@{j} idx true false true) in
 let fl:=constr:(CDNormalizerFlipAxis.CDNormalizerFlipAxis.to_signed@{j} idx false true (negb false)) in
 let fr:=constr:(CDNormalizerFlipAxis.CDNormalizerFlipAxis.to_signed@{j} idx true false (negb false)) in
 certify h hh idx false nv sv fv tn fl fr. Defined.
Local Ltac read_interchange a z :=
 let ta:=type of a in let t:=eval cbv beta zeta delta [D.north D.south] in ta in
 lazymatch t with @change _ _ _ _ _ _ _ _ _ _ _ ?u ?w _ ?direct _ ?direct' ?raw ?upper
  (@comp ?T ?V ?W ?f ?g ?x0 ?x1 ?x2 ?x3 ?s ?s' ?t ?t' ?y ?y' _ ?v _ ?i ?i' ?j ?j' ?first ?second) = ?last =>
  exact (@CDNormalizerChangedInterchange.CDNormalizerChangedInterchange.computed
    T V W f g x0 x1 x2 x3 s s' t t' y y' u v w i i' j j' first second direct direct' raw upper last a z)
 end.
Let observe (b:Bool):=CDCarrierDoubleRead.CDCarrierDoubleRead.observe
 (CDCarrierEquatorialImage.CDCarrierEquatorialImage.common_shape h b) true false
 (CDCarrierEquatorialImage.CDCarrierEquatorialImage.initial h b).
Definition north_interchange:=ltac:(let z:=constr:(observe true) in read_interchange north z).
Definition south_interchange:=ltac:(let z:=constr:(observe false) in read_interchange south z).
End Hemisphere.
End CDCarrierFourFaces.
