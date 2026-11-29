From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require AngularConeLabels.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MeridianFromCodes.
Import ThreeRaySegments.ThreeRaySegments.
Local Notation ray:=OuterConeContraction.OuterConeContraction.ray.
Local Notation wire:=OuterConeContraction.OuterConeContraction.wire.
Local Notation segment:=OuterConeContraction.OuterConeContraction.segment.
Local Notation data:=GraphConeCoordinates.GraphConeCoordinates.data.
Local Notation radial:=GraphConeCoordinates.GraphConeCoordinates.radial.
Local Notation ct:=ThreeRayConeData.ThreeRayConeData.tag.
Local Notation cw:=ThreeRayConeData.ThreeRayConeData.wire.
Local Notation ch:=ThreeRayConeData.ThreeRayConeData.weight.
Local Notation cone:=ThreeRayConeData.ThreeRayConeData.cone.
Local Notation angle:=ThreeRayConeData.ThreeRayConeData.angle.
Local Notation et:=EquatorialMeridianCone.EquatorialMeridianCone.tag.
Local Notation el:=EquatorialMeridianCone.EquatorialMeridianCone.line.
Local Notation eh:=EquatorialMeridianCone.EquatorialMeridianCone.weights.
Local Notation rewire:=ConeRelabel.ConeRelabel.rewire.
Local Notation move:=ConeRelabel.ConeRelabel.move.
Local Notation allowed:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Local Notation path_meridian:=MixedPolarMeridian.MixedPolarMeridian.path.
Local Notation draw:=EquatorialMeridianCone.EquatorialMeridianCone.draw.
Section Change.
Context `{Funext}{N A D U S E V:Type}{hA:IsHSet A}{hD:IsHSet D}
 (one:IsTrunc 1 (Join A D))(l r:E->V)(t:V->labels N A D)(j:forall e,adjacent (t(l e))(t(r e)))
 (pole:S->A+D)(ok:forall s z,allowed (pole s) (t z)).
Let tags:=ct o t.
Let wires e:=cw _ _ (j e).
Context (physical:data l r (ray o tags) (fun e=>segment _ _ (wires e)))
 (v:U->Join A D)(m:forall s u,v u=angle(pole s))
 (code:V->N+U)(arr:forall e,wire (code(l e)) (code(r e))).
Let labels':=et v o code.
Let lines e:=el v _ _ (arr e).
Context (label:forall z,tags z=labels' z)
 (next:forall e,rewire (label(l e))(label(r e))(wires e)=lines e)
 (weight:forall s z,move (angle(pole s)) (label z) (ch (pole s) _ (ok s z))
      =eh v (angle(pole s)) (m s) (code z))
 (read:Coeq l r->Join N U)(agrees:read==draw l r code arr).
Let changed:=ConeRelabel.ConeRelabel.changed one l r physical.1 tags wires physical.2.1 physical.2.2
 (angle o pole) (fun s z=>ch (pole s) _ (ok s z)) (fun s e=>ThreeRayConeData.ThreeRayConeData.lawful (pole s) _ _ (j e) _ _)
 labels' label lines next (fun s z=>eh v _ (m s) (code z)) weight
 (fun s e=>EquatorialMeridianCone.EquatorialMeridianCone.laws v _ (m s) _ _ (arr e)).
Let converted:data l r (ray o labels') (fun e=>segment _ _ (lines e)):=
 (physical.1;(changed.1;changed.2.1)).
Let F:=functor_join (idmap:N->N) v.
Definition comparison:=EquatorialMeridianCone.EquatorialMeridianCone.compare v l r code arr converted read agrees.
Definition at_node z:(comparison (coeq z) @ ap F (agrees(coeq z))) @
 EquatorialMeridianCone.EquatorialMeridianCone.vertex v (code z)=physical.2.1 z @ ap ray (label z):=
 EquatorialMeridianCone.EquatorialMeridianCone.compares_node v l r code arr converted read agrees z
 @ fst changed.2.2 z.
Definition meridian s z: radial l r tags wires (cone l r t j (pole s) (ok s)) physical z=
 comparison z @ path_meridian v (angle(pole s)) (m s) (read z):=
 snd changed.2.2 s z @ (EquatorialMeridianCone.EquatorialMeridianCone.compares_radial v (angle(pole s))
  (m s) l r code arr converted read agrees z)^.
End Change.
End MeridianFromCodes.
