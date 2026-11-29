Require CDNormalizerColumnSquare.
(** Coherent exchange of the two edges making up a signed meridian. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension.
Require CDNormalizerCarrierLongitude.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCarrierAngles.
Definition exchange {T V:Type}(f:T->V){x y z:T}{z':V}(g:f z=z')
  (p:x=z)(r:y=z){p':f x=z'}{r':f y=z'}(a:ap f p @ g=p')(b:ap f r @ g=r'):
  ap (ap f) (CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair p r) @ (ap_V f (p @ r^) @ ap inverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.pair_mark f g p r a b))
  = CDNormalizerColumnSquare.CDNormalizerColumnSquare.pair_mark f g r p b a @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair p' r'.
Proof. destruct a,b,g,p,r. reflexivity. Defined.
Definition moving {I J X Y:Type}(t:I->J)(f:X->Y){x z:X}
  (a:I->x=z)(b:I->z=x)(u:J->f x=f z)(v:J->f z=f x)
  (sw:forall i,b i=(a i)^)(sw':forall j,v j=(u j)^)
  (e:forall i,ap f (a i)=u (t i))(d:forall i,ap f (b i)=v (t i))
  (eq:forall i,ap (ap f) (sw i) @ (ap_V f (a i) @ ap inverse (e i))=d i @ sw' (t i))
  {i j:I}(s:i=j):
  ap (ap f) (sw i @ ap (fun w=>(a w)^) s) @ (ap_V f (a j) @ ap inverse (e j))=
    (d i @ sw' (t i)) @ ap (fun x=>(u x)^) (ap t s).
Proof. destruct s. cbn [ap]. rewrite !concat_p1. apply eq. Defined.
Definition cross {I T:Type}(v w:I->T)(swap:forall i,v i=w i){x y z:I}
  {t:T}{p:t=v x}(b:x=y)(c:y=z)(d:x=z)(h:b@c=d):
  (p @ swap x) @ ap w d = ((p @ ap v b) @ swap y) @ ap w c.
Proof. destruct h,b,c. cbn [ap concat]. rewrite !concat_p1. reflexivity. Defined.
Definition cancel_round {T:Type}{x y z w:T}(a:x=y)(b:x=z)(c:y=w):
  (a^ @ b) @ ((b^ @ a) @ c)=c.
Proof. destruct a,b,c. reflexivity. Defined.
End CDNormalizerCarrierAngles.
