From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.WildCat Require Import Core.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Definition second_loops {X:Type}(x:X):=idpath x=idpath x.
Definition direct_action {A B:Type}(f:A->B)(x:A)(v:second_loops x):second_loops(f x):=
 ap (@ap _ _ f x x) v.
Definition carry_second {A:Type}{x y:A}(p:x=y):second_loops x->second_loops y:=
 transport second_loops p.
Definition strict_loop_map {A B:Type}(f:A->B)(x:A):loops[A,x]->*loops[B,f x]:=
 Build_pMap (@ap _ _ f x x) idpath.
Definition strict_loop_beta {A B:Type}(f:A->B)(x:A):
 fmap loops (@Build_pMap [A,x] [B,f x] f idpath)==*strict_loop_map f x.
Proof.
 snapply Build_pHomotopy.
 - intro p. exact (concat_1p _ @ concat_p1 _).
 - reflexivity.
Defined.
Definition based_second_action {A B:Type}(f:A->B)(x:A){y:B}(p:f x=y)(v:second_loops x):
 carry_second p (direct_action f x v)=
 fmap loops (fmap loops (@Build_pMap [A,x] [B,y] f p)) v.
Proof.
 destruct p. exact ((fmap2 loops (strict_loop_beta f x) v @ strict_loop_beta (@ap _ _ f x x) 1 v)^).
Defined.
