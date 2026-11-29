From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Module ChartReadingAtVertex.
Section Reading.
Context {U V W X:Type}(f:U->V)(tr:V->W)(g:U->W)(h:tr o f==g).
Definition at_vertex {x y:U}(p:x=y){s:W}(q:g y=s)(step:tr(f y)=s)(calibrated:h y @ q=step):
 h x @ (ap g p @ q)=ap tr (ap f p) @ step.
Proof.
 destruct p. cbn [ap]. rewrite !concat_1p. exact calibrated.
Defined.
End Reading.
Section Coordinates.
Context {V C D E:Type}(s:V->V)(f:C->D)(read:D->E).
Let g:=functor_join s f.
Definition on_angle {x:Join V C}{n m:C}(p:x=joinr n)(q:n=m):
 ap g (p @ ap joinr q)=ap g p @ ap joinr (ap f q).
Proof. rewrite ap_pp. apply ap. destruct q. reflexivity. Defined.
Definition split_at {X Y:Type}(k:X->Y){x y:X}(q:x=y){a:Y}{z:Type}(u:Y->z)(p:k y=a):
 ap (u o k) q @ ap u p = ap u (ap k q @ p).
Proof. rewrite (ap_compose k u),ap_pp. reflexivity. Defined.
End Coordinates.
End ChartReadingAtVertex.
