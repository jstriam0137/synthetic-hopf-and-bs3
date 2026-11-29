From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Spaces.List Require Import Core.
Require Import TriangleRewriting.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Section Central.
Context {V G:Group}(k:GroupHomomorphism V G).
Definition weighted (v:V)(x y:G):=x=k v*y.
Definition weight_id {x y:G} (h:x=y):weighted mon_unit x y:=
 h @ (ap (fun g=>g*y) (grp_homo_unit k) @ grp_unit_l y)^.
Definition weight_cat {u v:V}{x y z:G}(p:weighted u x y)(q:weighted v y z):
 weighted (u*v) x z :=
 p @ ap (fun g=>k u*g) q @ grp_assoc _ _ _ @ ap (fun g=>g*z) (grp_homo_op k u v)^.
Definition weight_inv {v:V}{x y:G}(p:weighted v x y):weighted (inv v) y x :=
 (grp_inv_V_gg (k v) y)^ @ ap (fun g=>inv (k v)*g) p^ @ ap (fun g=>g*x) (grp_homo_inv k v)^.
Context (central_image:forall v g,k v*g=g*k v)(a c z:G).
Local Notation read:=(run a c z).
Local Notation val:=(value a c z).
Definition weight_prefix (pre:list triangle_letter){v:V}{x y:G}(p:weighted v x y):
 weighted v (read pre x) (read pre y) :=
 ap (read pre) p @ run_product a c z pre (k v*y) @ grp_assoc _ _ _ @
 ap (fun g=>g*y) (central_image v (val pre))^ @ (grp_assoc _ _ _)^ @
 ap (fun b=>k v*b) (run_product a c z pre y)^.
Definition weight_from_value (l r:list triangle_letter)(v:V)(p:weighted v (val l) (val r))(t:G):
 weighted v (read l t) (read r t) :=
 run_product a c z l t @ ap (fun b=>b*t) p @ (grp_assoc _ _ _)^ @
 ap (fun b=>k v*b) (run_product a c z r t)^.
Definition weight_loop {v:V}{x:G}(p:weighted v x x):k v=mon_unit :=
 (@grp_cancelR1 G (k v) x)^-1 p^.
End Central.
