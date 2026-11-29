(** Pasting the two longitude changes outside a transverse square. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Suspension Spaces.Spheres.
Require CDNormalizerProjectedDiamond.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDExteriorCancellation.
Module D:=CDNormalizerProjectedDiamond.CDNormalizerProjectedDiamond.
Local Notation C:=(Sphere@{Set} 1).
Definition cylinder {A X:Type}{f g:A->X}(h:f==g){x y:A}(r:x=y):
  PathSquare (h x) (h y) (ap f r) (ap g r):=sq_path (concat_Ap h r)^.
Local Definition fixed {X:Type}{x y z:X}(p:x=y)(q:y=z):
  sq_path (concat_1p_p1 (p@q))^=
  sq_concat_v (sq_path (concat_1p_p1 p)^) (sq_path (concat_1p_p1 q)^).
Proof. destruct p,q. reflexivity. Defined.
Definition compose {A X:Type}{f g k:A->X}(h:f==g)(j:g==k){x y:A}(r:x=y):
  cylinder (fun u=>h u @ j u) r=sq_concat_v (cylinder h r) (cylinder j r).
Proof. destruct r. exact (fixed (h x) (j x)). Defined.

Local Definition trim {X:Type}{x y:X}(p:x=y):1 @ (p @ 1)=p:=concat_1p _ @ concat_p1 _.
Local Definition trim_square {X:Type}{a b c d:X}{p:a=b}{q:c=d}{r:a=c}{s:b=d}
  (m:PathSquare p q r s):
  sq_GGcc (trim p) (trim q)
    (sq_concat_v (sq_1G (idpath r)) (sq_concat_v m (sq_1G (idpath s))))=m.
Proof. destruct m. reflexivity. Defined.
Section Paste.
Context (t b l l' r r':C)(u:l=l')(v:r=r')
  (inner:D.square_at ((t,b),(l',r))).
Let before:PathSquare 1 1 (merid l) (merid l'):=sq_1G (ap merid u).
Let after:PathSquare 1 1 (merid r)^ (merid r')^:=sq_1G (ap (fun s:C=>(merid s)^) v).
Definition pasted:D.square_at ((t,b),(l,r')):=
  sq_GGcc (trim (merid t)) (trim (merid b)^) (sq_concat_v before (sq_concat_v inner after)).
Definition same_frame:(((t,b),(l,r'));pasted)=(((t,b),(l',r));inner):>D.framed.
Proof.
  unfold pasted,before,after. revert inner. destruct u,v. intro z.
  apply (path_sigma' _ 1). apply trim_square.
Defined.
End Paste.

Section Rebase.
Context {X:Type}{a b c d e f:X}
 {p p':a=b}{q q':c=d}{r r':a=c}{s s':b=d}{t t':b=e}{u u':d=f}{v v':e=f}
 (ep:p=p')(eq:q=q')(er:r=r')(es:s=s')(et:t=t')(eu:u=u')(ev:v=v')
 (one:PathSquare p q r s)(two:PathSquare t u s v).
Definition mark_composite:
  sq_GGGG (ep @@ et) (eq @@ eu) er ev (sq_concat_v one two)=
  sq_concat_v (sq_GGGG ep eq er es one) (sq_GGGG et eu es ev two).
Proof. destruct ep,eq,er,es,et,eu,ev. reflexivity. Defined.
End Rebase.

Section ThreePieces.
Context (t b l l' r r':C)(u:l=l')(v:r=r').
Local Notation N:=(@North C).
Local Notation S:=(@South C).
Context {p0:N=N}{q0:S=S}{p1:N=S}{q1:S=N}{p2:S=S}{q2:N=N}
 {x x':N=S}{y y':S=N}
 (e0:p0=1)(f0:q0=1)(e1:p1=merid t)(f1:q1=(merid b)^)(e2:p2=1)(f2:q2=1)
 (xl:x=merid l)(xm:x'=merid l')(ym:y=(merid r)^)(yr:y'=(merid r')^)
 (pre:PathSquare p0 q0 x x')(mid:PathSquare p1 q1 x' y)(post:PathSquare p2 q2 y y')
 (pre_angle:sq_GGGG e0 f0 xl xm pre = sq_1G (ap merid u))
 (post_angle:sq_GGGG e2 f2 ym yr post = sq_1G (ap (fun z:C=>(merid z)^) v)).
Let center_square:=sq_GGGG e1 f1 xm ym mid.
Definition full (z:PathSquare (p0@(p1@p2)) (q0@(q1@q2)) x y'):D.square_at ((t,b),(l,r')):=
  sq_GGcc (trim (merid t)) (trim (merid b)^)
    (sq_GGGG (e0 @@ (e1 @@ e2)) (f0 @@ (f1 @@ f2)) xl yr z).
Definition cancel (z:PathSquare (p0@(p1@p2)) (q0@(q1@q2)) x y')
  (pasting:z=sq_concat_v pre (sq_concat_v mid post)):
  (((t,b),(l,r'));full z)=(((t,b),(l',r));center_square):>D.framed.
Proof.
  refine (ap (fun s=>exist D.square_at ((t,b),(l,r')) s) _ @ same_frame _ _ _ _ _ _ u v center_square).
  unfold full,pasted. apply (ap (sq_GGcc _ _)).
  refine (ap (sq_GGGG _ _ _ _) pasting @ mark_composite e0 f0 xl xm
    (e1 @@ e2) (f1 @@ f2) yr pre (sq_concat_v mid post) @ _).
  refine (ap011 (@sq_concat_v _ _ _ _ _ _ _ _ _ _ _ _ _ _) pre_angle _).
  exact (mark_composite e1 f1 xm ym e2 f2 yr mid post @ ap (sq_concat_v center_square) post_angle).
Defined.
End ThreePieces.
End CDExteriorCancellation.
