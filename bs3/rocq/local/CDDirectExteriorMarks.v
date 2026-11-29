From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Suspension Spaces.Spheres.
Require CDExteriorCancellation.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDDirectExteriorMarks.
Module K:=CDExteriorCancellation.CDExteriorCancellation.
Definition fuse {T:Type}{w x y z:T}
  {p p0 p1 p2:w=x}{q q0 q1 q2:y=z}{r r':w=y}{s s':x=z}
  (a:p=p0)(b:q=q0)(c:p0=p1)(d:q0=q1)(e:r=r')(f:s=s')(g:p1=p2)(h:q1=q2)
  (v:PathSquare p q r s):
  sq_GGGG ((a @ c) @ g) ((b @ d) @ h) e f v=
    sq_GGcc g h (sq_GGGG c d e f (sq_GGcc a b v)).
Proof. destruct a,b,c,d,e,f,g,h. reflexivity. Defined.
Section Full.
Local Notation C:=(Sphere@{Set} 1).
Local Notation N:=(@North C).
Local Notation S:=(@South C).
Context (t b l r:C){p:N=S}{q:S=N}
  {p0:N=N}{p1:N=S}{p2:S=S}{q0:S=S}{q1:S=N}{q2:N=N}
  {x:N=S}{y:S=N}
  (dp:p=p0@(p1@p2))(dq:q=q0@(q1@q2))
  (e0:p0=1)(f0:q0=1)(e1:p1=merid t)(f1:q1=(merid b)^)(e2:p2=1)(f2:q2=1)
  (xl:x=merid l)(yr:y=(merid r)^).
Definition top:=((dp @ (e0 @@ (e1 @@ e2))) @ K.trim (merid t)).
Definition bottom:=((dq @ (f0 @@ (f1 @@ f2))) @ K.trim (merid b)^).
Definition full (v:PathSquare p q x y):
  sq_GGGG top bottom xl yr v=K.full t b l r e0 f0 e1 f1 e2 f2 xl yr (sq_GGcc dp dq v):=
  fuse dp dq _ _ xl yr _ _ v.
End Full.
Section Compare.
Local Notation C:=(Sphere@{Set} 1).
Local Notation N:=(@North C).
Local Notation S:=(@South C).
Context (t b l l' r r':C)(u:l=l')(v:r=r')
  {p:N=S}{q:S=N}{p0:N=N}{p1:N=S}{p2:S=S}{q0:S=S}{q1:S=N}{q2:N=N}
  {x x':N=S}{y y':S=N}
  (dp:p=p0@(p1@p2))(dq:q=q0@(q1@q2))
  (e0:p0=1)(f0:q0=1)(e1:p1=merid t)(f1:q1=(merid b)^)(e2:p2=1)(f2:q2=1)
  (xl:x=merid l)(xm:x'=merid l')(ym:y=(merid r)^)(yr:y'=(merid r')^)
  (pre:PathSquare p0 q0 x x')(middle:PathSquare p1 q1 x' y)(post:PathSquare p2 q2 y y')
  (before:sq_GGGG e0 f0 xl xm pre=sq_1G (ap merid u))
  (after:sq_GGGG e2 f2 ym yr post=sq_1G (ap (fun s:C=>(merid s)^) v)).
Definition finish (z:PathSquare p q x y')
  (pasting:sq_GGcc dp dq z=sq_concat_v pre (sq_concat_v middle post))
  (target:K.D.framed)
  (central:(((t,b),(l',r));sq_GGGG e1 f1 xm ym middle)=target):
  (((t,b),(l,r'));sq_GGGG (top t dp e0 e1 e2) (bottom b dq f0 f1 f2) xl yr z)=target.
Proof.
  refine (ap (fun s=>exist K.D.square_at ((t,b),(l,r')) s)
    (full t b l r' dp dq e0 f0 e1 f1 e2 f2 xl yr z) @ _).
  exact (K.cancel t b l l' r r' u v e0 f0 e1 f1 e2 f2 xl xm ym yr
    pre middle post before after _ pasting @ central).
Defined.
End Compare.
End CDDirectExteriorMarks.
