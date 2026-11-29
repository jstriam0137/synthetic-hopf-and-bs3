From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require ThreeRayConeData EquatorialMeridianCone ConeRelabel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module AngularConeLabels.
Local Notation ct:=ThreeRayConeData.ThreeRayConeData.tag.
Local Notation cw:=ThreeRayConeData.ThreeRayConeData.wire.
Local Notation ch:=ThreeRayConeData.ThreeRayConeData.weight.
Local Notation et:=EquatorialMeridianCone.EquatorialMeridianCone.tag.
Local Notation el:=EquatorialMeridianCone.EquatorialMeridianCone.line.
Local Notation eh:=EquatorialMeridianCone.EquatorialMeridianCone.weights.
Local Notation wire:=OuterConeContraction.OuterConeContraction.wire.
Local Notation rewire:=ConeRelabel.ConeRelabel.rewire.
Local Notation move:=ConeRelabel.ConeRelabel.move.
Local Notation allowed:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Import ThreeRaySegments.ThreeRaySegments.
Section axial.
Context {N A D U:Type}{hN:IsHSet N}{hA:IsHSet A}{hD:IsHSet D}(g:U->D).
Local Notation code:=(functor_sum (idmap:N->N) (fun u:U=>inr(g u):A+D)).
Local Notation view:=(fun u:U=>@joinr A D (g u)).
Definition axial_tag {x:labels N A D}(y:N+U)(p:x=code y):ct x=et view y.
Proof. destruct p^. destruct y;reflexivity. Defined.
Definition axial_wire {x x':labels N A D}(y y':N+U)(p:x=code y)(r:x'=code y')
 (e:adjacent x x')(j:wire y y'):
 rewire (axial_tag y p) (axial_tag y' r) (cw x x' e)=el view y y' j.
Proof.
 destruct p^,r^. assert (pr:p=1) by apply path_ishprop. assert (rr:r=1) by apply path_ishprop. rewrite pr,rr. destruct y as [n|a],y' as [k|b].
 - apply path_ishprop.
 - apply path_ishprop.
 - apply path_ishprop.
 - destruct j. assert (ee:e=1) by apply path_ishprop. destruct ee^. reflexivity.
Defined.
Definition axial_weight (s:A) {x:labels N A D}(y:N+U)(p:x=code y)
 (h:allowed (inl s) x):
 move (joinl s) (axial_tag y p) (ch (inl s) x h)=eh view (joinl s) (fun u=>(jglue s (g u))^) y.
Proof. destruct p^. assert (pr:p=1) by apply path_ishprop. rewrite pr. destruct y as [n|u];[apply path_ishprop|reflexivity]. Defined.
End axial.
Section diagonal.
Context {N A D:Type}{hN:IsHSet N}{hA:IsHSet A}{hD:IsHSet D}.
Local Notation code:=(functor_sum (idmap:N->N) (@inl A D)).
Local Notation view:=(@joinl A D).
Definition diagonal_tag {x:labels N A D}(y:N+A)(p:x=code y):ct x=et view y.
Proof. destruct p^. destruct y;reflexivity. Defined.
Definition diagonal_wire {x x':labels N A D}(y y':N+A)(p:x=code y)(r:x'=code y')
 (e:adjacent x x')(j:wire y y'):
 rewire (diagonal_tag y p) (diagonal_tag y' r) (cw x x' e)=el view y y' j.
Proof.
 destruct p^,r^. assert (pr:p=1) by apply path_ishprop. assert (rr:r=1) by apply path_ishprop. rewrite pr,rr. destruct y as [n|a],y' as [k|b].
 - apply path_ishprop.
 - apply path_ishprop.
 - apply path_ishprop.
 - destruct j. assert (ee:e=1) by apply path_ishprop. destruct ee^. reflexivity.
Defined.
Definition diagonal_weight (s:D) {x:labels N A D}(y:N+A)(p:x=code y)
 (h:allowed (inr s) x):
 move (joinr s) (diagonal_tag y p) (ch (inr s) x h)=eh view (joinr s) (fun u=>(jglue u s)) y.
Proof. destruct p^. assert (pr:p=1) by apply path_ishprop. rewrite pr. destruct y as [n|u];[apply path_ishprop|reflexivity]. Defined.
End diagonal.
End AngularConeLabels.
