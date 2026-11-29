From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
Require Import CentralWordPaths.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Section Shifts.
Context {V G:Group}(k:GroupHomomorphism V G)(comm:forall v g,k v*g=g*k v).
Definition weight_product {u v:V}{x a y b:G}(p:weighted k u x a)(q:weighted k v y b):
 weighted k (u*v) (x*y) (a*b).
Proof. unfold weighted in *. rewrite p,q.
 refine (grp_assoc _ _ _ @ ap (fun t=>t*b) ((grp_assoc _ _ _)^ @
   ap (fun t=>k u*t) (comm v a)^ @ grp_assoc _ _ _) @ (grp_assoc _ _ _)^ @ _).
 exact (ap (fun t=>t*(a*b)) (grp_homo_op k u v)^).
Defined.
Definition equal_coefficients (r v w:V)(zero:k r=mon_unit)(eq:v=r*w):k v=k w :=
 ap k eq @ grp_homo_op k r w @ ap (fun g=>g*k w) zero @ grp_unit_l (k w).
Definition rewrite_under_weight {v:V}{x y z:G}(w:weighted k v x y)(e:y=z):weighted k v x z:=
 w @ ap (fun t=>k v*t) e.
Definition commute_shifts (u v:V)(a b:G)(ab:a*b=b*a)(uv:u*v=v*u):
 (k u*a)*(k v*b)=(k v*b)*(k u*a).
Proof.
 pose (s:=@weight_product u v (k u*a) a (k v*b) b idpath idpath).
 pose (t:=@weight_product v u (k v*b) b (k u*a) a idpath idpath).
 exact (s @ ap011 (.*.) (ap k uv) ab @ t^).
Defined.
End Shifts.
