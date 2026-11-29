From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require RimNormalMark.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PhysicalNormalGauge.
Local Notation label:=ThreeRayRim.ThreeRayRim.label.
Local Notation ray:=ThreeRaySegments.ThreeRaySegments.ray.
Local Notation see:=IncidenceFans.IncidenceFans.ray.
Local Notation include:=ThreeRayRim.ThreeRayRim.include.
Local Notation node:=ThreeRayRim.ThreeRayRim.node.
Section Normal.
Context {Z X A D V:Type}(draw:Z->X)(paint:X->ThreeRaySegments.ThreeRaySegments.space Bool A D)
 (color:Z->ThreeRaySegments.ThreeRaySegments.labels Bool A D)
 (beta:forall z,paint(draw z)=ray(color z)).
Definition follows {x y:Z}(p:x=y):
 ap paint (ap draw p) @ beta y=beta x @ ap ray (ap color p).
Proof. destruct p. exact (concat_1p _ @ (concat_p1 _)^). Defined.
Context (side:V->A+D)(set:IsHSet (ThreeRaySegments.ThreeRaySegments.labels Bool A D)).
Definition marked {x y:Z}(p:x=y)(b:Bool)(k:Bool+V)
 (hit:color x=label side k)(normal:k=inl b)(right:color y=inl b):
 ((beta x @ (ap ray hit @ node side k)) @ ap (include side) (ap see normal))=
 ap paint (ap draw p) @ (beta y @ ap ray right).
Proof.
 destruct p. cbn [ap]. rewrite concat_1p,concat_pp_p. apply whiskerL.
 exact (RimNormalMark.RimNormalMark.labeled_normal side b k hit normal right set).
Defined.
End Normal.
End PhysicalNormalGauge.
