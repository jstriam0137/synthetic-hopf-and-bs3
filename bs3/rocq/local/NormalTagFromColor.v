From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require RimNormalMark.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module NormalTagFromColor.
Local Notation label:=ThreeRayRim.ThreeRayRim.label.
Local Notation see:=IncidenceFans.IncidenceFans.ray.
Definition reflect {V A D:Type}(side:V->A+D)(k:Bool+V)(b:Bool):
 label side k=inl b -> k=inl b.
Proof. destruct k as [a|v].
 - intro p. exact (ap inl (path_sum_inl _ p)).
 - intro p. exact (Empty_rec (inr_ne_inl _ _ p)).
Defined.
Definition at_mark {B V A D:Type}(color:B->ThreeRaySegments.ThreeRaySegments.labels Bool A D)
 (side:V->A+D){x y:B}(loc:x=y)(k:Bool+V)(b:Bool)
 (hit:color x=label side k)(physical:color y=inl b):k=inl b:=
 reflect side k b (hit^ @ ap color loc @ physical).
Definition gauge {V S X:Type}`{IsHSet V}{x:X}(raw:X->Join S (Join Bool V))
 {z:Join Bool V}(b:Bool)(pre:raw x=joinr z){k:Bool+V}(code:z=see k)
 (p q:k=inl b)(actual:raw x=joinr(joinl b))(given:actual=pre @ ap joinr (code @ ap see p)):
 actual=pre @ ap joinr (code @ ap see q):=
 given @ ap (fun u=>pre @ ap joinr (code @ ap see u)) (path_ishprop p q).
End NormalTagFromColor.
