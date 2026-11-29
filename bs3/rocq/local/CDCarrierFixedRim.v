From HoTT Require Import Basics Types Homotopy.Join.
Require CDNormalizerCarrierAngles CDNormalizerCarrierMarkings CDNormalizerAngularSlide.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierFixedRim.
Local Notation moving:=CDNormalizerCarrierAngles.CDNormalizerCarrierAngles.moving.
Local Notation cross:=CDNormalizerCarrierAngles.CDNormalizerCarrierAngles.cross.
Section Units.
Context {A B:Type}(f:A->B){x y:A}(p:x=y){z w:B}
 (r:f y=w)(s:f x=z)(k:z=w)(n:ap f p @ r=s@k).
Local Definition motion:ap f (p@1) @ r=(s@k)@1.
Proof. rewrite !concat_p1. exact n. Defined.
Local Definition crossing:(s@k)@1=((s@1)@k)@1.
Proof. rewrite !concat_p1. reflexivity. Defined.
Definition constant:(motion@crossing) @ (concat_p1 _ @ whiskerR (concat_p1 s) k)
 = ap (fun d=>ap f d @ r) (concat_p1 p) @ n.
Proof.
 unfold motion,crossing. destruct p,s,k. revert r n.
 srapply CDNormalizerAngularSlide.CDNormalizerAngularSlide.just_unit. reflexivity.
Defined.
End Units.
Section Corner.
Context {I J X Y:Type}(t:I->J)(f:X->Y){x z:X}
  (a:I->x=z)(b:I->z=x)(u:J->f x=f z)(v:J->f z=f x)
  (sw:forall i,b i=(a i)^)(sw':forall j,v j=(u j)^)
  (e:forall i,ap f (a i)=u (t i))(d:forall i,ap f (b i)=v (t i))
  (eq:forall i,ap (ap f) (sw i) @ (ap_V f (a i) @ ap inverse (e i))=d i @ sw' (t i))(i:I).
Let s:=d i. Let k:=sw' (t i).
Let right:=ap_V f (a i) @ ap inverse (e i).
Definition fixed:
 ((moving t f a b u v sw sw' e d eq (i:=i) 1 @
  cross v (fun j=>(u j)^) sw' (p:=s) 1 1 1 1) @ (concat_p1 _ @ whiskerR (concat_p1 s) k))
 = ap (fun g=>ap (ap f) g @ right) (concat_p1 (sw i)) @ eq i.
Proof.
 exact (constant (ap f) (sw i) right s k (eq i)).
Defined.
End Corner.
End CDCarrierFixedRim.
