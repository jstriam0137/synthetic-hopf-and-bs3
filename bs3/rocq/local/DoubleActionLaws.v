From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.WildCat Require Import Core.
Require Import BasedDoubleAction ProductDoubleLoops.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Definition carry_pp {A:Type}{x y z:A}(p:x=y)(q:y=z)(u:second_loops x):
 carry_second (p@q) u=carry_second q(carry_second p u).
Proof. destruct p,q. reflexivity. Defined.
Definition carry_action {A B:Type}(f:A->B){a b:A}(p:a=b)(v:second_loops a):
 carry_second (ap f p) (direct_action f a v)=direct_action f b(carry_second p v).
Proof. destruct p. reflexivity. Defined.
Definition carry_pair {A B:Type}{a a':A}{b b':B}(p:a=a')(q:b=b')(u:second_loops a)(v:second_loops b):
 carry_second (path_prod' p q) (pair_double a b u v)=pair_double a' b' (carry_second p u) (carry_second q v).
Proof. destruct p,q. reflexivity. Defined.
Definition direct_composite {A B C:Type}(f:A->B)(g:B->C)(x:A)(u:second_loops x):
 direct_action (g o f) x u=direct_action g (f x)(direct_action f x u).
Proof.
 pose (h:=fun p:x=x=>ap_compose f g p).
 refine ((concat_p1 _)^ @ concat_Ap h u @ concat_1p _ @ _).
 exact (ap_compose (@ap _ _ f x x) (@ap _ _ g (f x)(f x)) u).
Defined.
Definition direct_id {A:Type}(x:A)(u:second_loops x):direct_action idmap x u=u.
Proof. pose (h:=fun p:x=x=>ap_idmap p).
 exact ((concat_p1 _)^ @ concat_Ap h u @ concat_1p _ @ ap_idmap u).
Defined.
Definition direct_const {A B:Type}(y:B)(x:A)(u:second_loops x):direct_action (fun _:A=>y) x u=1.
Proof. pose (h:=fun p:x=x=>ap_const p y).
 exact ((concat_p1 _)^ @ concat_Ap h u @ concat_1p _ @ ap_const u (idpath y)).
Defined.
Definition carry_based_post {A B C:Type}(f:A->B)(g:B->C)(x:A){b:B}{c:C}
 (p:f x=b)(q:g b=c)(v:second_loops (f x)):
 carry_second (ap g p @ q) (direct_action g (f x) v)
 =carry_second q (direct_action g b (carry_second p v)).
Proof. exact (carry_pp _ _ _ @ ap (carry_second q) (carry_action g p v)). Defined.
