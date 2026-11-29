From HoTT Require Import Basics Types.
Local Open Scope path_scope.
Module GeometryRayAlgebra.
Definition natural {A B P Q:Type}(f:A->B)(c:B->Q)(r:A->P)(g:P->Q)
 (h:c o f==g o r){x y:A}(n:x=y):
 h x @ ap g (ap r n)=ap c (ap f n) @ h y.
Proof. destruct n. rewrite concat_p1,concat_1p. reflexivity. Defined.
Definition back {A B:Type}(e:A<~>B)(a:A){b:B}(p:b=e a):e^-1 b=a:=
 ap e^-1 p @ eissect e a.
Definition forward {A B:Type}(e:A<~>B)(a:A){b:B}(p:b=e a):
 ap e (back e a p)=eisretr e b @ p.
Proof.
 revert b p. refine (paths_ind_r _ _ _).
 unfold back. cbn [ap]. rewrite concat_1p,concat_p1. symmetry. apply eisadj.
Defined.
Definition reading {A B C:Type}(f:B->C)(e:A<~>B)(a:A){b:B}(p:b=e a):
 ap (f o e) (back e a p)=ap f (eisretr e b) @ ap f p:=
 ap_compose e f (back e a p) @ ap (ap f) (forward e a p) @ ap_pp f _ _.
Definition axial {A B C:Type}(f:B->C)(e:A<~>B)(a:A){b:B}(p:b=e a):
 ap f (eisretr e b)^ @ ap (f o e) (back e a p)=ap f p.
Proof. rewrite reading,ap_V. apply concat_V_pp. Defined.
Definition diagonal {A B C D E:Type}(s:D->E)(f:C->D)(e:B<~>C)(k:A<~>B)
 (a:A){c:C}(p:c=e (k a)):
 ap (s o ((f o e) o k)) (back k a (back e (k a) p))=
 ap s (ap (f o e) (eisretr k (e^-1 c)) @ ap f (eisretr e c)) @ ap s (ap f p).
Proof.
 refine (reading (s o (f o e)) k a (back e (k a) p) @ _).
 refine (ap (concat _) (reading (s o f) e (k a) p) @ _).
 rewrite ap_pp, (ap_compose (f o e) s), !(ap_compose f s).
 apply concat_p_pp.
Defined.
Definition through {A B:Type}(f g:A->B)(t:f==g){x y a:A}(n:x=a)(d:y=a):
 (ap f (n @ d^) @ t y) @ ap g d=ap f n @ t a.
Proof. destruct d. rewrite concat_p1,concat_p1. reflexivity. Defined.
Definition paste {A B:Type}(f g:A->B)(t:f==g){x y a:A}(n:x=a)(d:y=a)
 {u v:B}(start:u=f x)(finish:g y=v)(last:v=g a)(read:finish @ last=ap g d):
 (((start @ ap f (n @ d^)) @ t y) @ finish) @ last=(start @ ap f n) @ t a.
Proof.
 rewrite !concat_pp_p,read. apply ap. rewrite <-concat_pp_p. apply through.
Defined.
End GeometryRayAlgebra.
