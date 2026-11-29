From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require ThreeRaySegments.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module ThreeRayPolarRadius.
Import ThreeRaySegments.ThreeRaySegments.
Section Polar.
Context {N A D:Type} {hN:IsHSet N}{hA:IsHSet A}{hD:IsHSet D}.
Definition allowed (p:A+D)(z:labels N A D):Type :=
 match p,z with inl a,inr(inl t)=>t=a | inr d,inr(inr u)=>u=d | _,_=>Unit end.
Definition pole (p:A+D):space N A D:=ray(inr p).
Definition radius (p:A+D)(z:labels N A D):allowed p z -> ray z=pole p.
Proof.
 destruct p as [a|d],z as [n|[t|u]];cbn.
 - exact (fun _=>jglue n (joinl a)).
 - exact (ap (fun t:A=>@joinr N (Join A D) (joinl t))).
 - exact (fun _=>ap joinr (jglue a u)^).
 - exact (fun _=>jglue n (joinr d)).
 - exact (fun _=>ap joinr (jglue t d)).
 - exact (ap (fun t:D=>@joinr N (Join A D) (joinr t))).
Defined.
Local Definition outward (n:N){x y:Join A D}(p:x=y):
 jglue n x @ ap joinr p=jglue n y.
Proof. destruct p. apply concat_p1. Defined.
Local Definition inward (n:N){x y:Join A D}(p:x=y):
 (jglue n x)^ @ jglue n y=ap joinr p.
Proof. destruct p. apply concat_Vp. Defined.
Local Definition along (p:A+D)(x y:labels N A D)(t:x=y)(u:allowed p x)(v:allowed p y):
 ap ray t @ radius p y v=radius p x u.
Proof. destruct t. refine (concat_1p _ @ ap (radius p x) _). destruct p as [i|j],x as [n|[a|d]];apply path_ishprop. Defined.
Definition dart (p:A+D)(x y:labels N A D)(c:adjacent x y)(u:allowed p x)(v:allowed p y):
 segment x y c @ radius p y v=radius p x u.
Proof.
 destruct x as [n|[a|d]],y as [m|[b|e]].
 all: try (destruct c; refine (concat_1p _ @ ap (radius p _) _); destruct p;apply path_ishprop).
 - destruct p as [t|w];cbn in *;[destruct v;apply concat_p1|apply outward].
 - destruct p as [t|w];cbn in *;[apply outward|destruct v;apply concat_p1].
 - destruct p as [t|w];cbn in *;[destruct u;apply concat_Vp|apply inward].
 - destruct p as [t|w];cbn in *.
   + destruct u. rewrite <-(ap_pp (@joinr N (Join A D))). exact (ap (ap (@joinr N (Join A D))) (concat_pV (jglue a e))).
   + destruct v. apply concat_p1.
 - destruct p as [t|w];cbn in *;[apply inward|destruct u;apply concat_Vp].
 - destruct p as [t|w];cbn in *.
   + destruct v. apply concat_p1.
   + destruct u. rewrite <-(ap_pp (@joinr N (Join A D))). exact (ap (ap (@joinr N (Join A D))) (concat_Vp (jglue b d))).
Defined.
End Polar.
End ThreeRayPolarRadius.
