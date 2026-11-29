From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.WildCat Require Import Core.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module LoopCharacterProduct.
Definition horizontal {Z:Type}{z:Z}{a a' b b':z=z}(p:a=a')(q:b=b'):a@b=a'@b':=
 whiskerR p b @ whiskerL a' q.
Local Definition on_paths {X Z:Type}{z:Z}(f g:X->z=z){x y:X}(p:x=y):
 ap (fun t=>f t @ g t) p=horizontal (ap f p)(ap g p).
Proof. destruct p. unfold horizontal. rewrite whiskerR_1p,whiskerL_p1. reflexivity. Defined.
Local Definition corrected {Z:Type}(z:Z)(a b:z=z)(pa:a=1)(pb:b=1)(p:a=a)(q:b=b):
 (horizontal pa pb)^ @ (horizontal p q @ horizontal pa pb)=
 (pa^ @ (p @ pa)) @ (pb^ @ (q @ pb)).
Proof. revert p q. revert a pa. simple refine (paths_ind_r _ _ _). revert b pb. simple refine (paths_ind_r _ _ _). intros p q. unfold horizontal. rewrite !whiskerR_p1_1,!whiskerL_1p_1. hott_simpl. Defined.
Section Product.
Context {X Z:pType}(f g:X->*loops Z).
Definition pair:X->*loops Z:=Build_pMap (fun x=>f x @ g x) (horizontal (point_eq f)(point_eq g)).
Definition on_pi (x:Pi1 X):fmap Pi1 pair x=sg_op (fmap Pi1 f x)(fmap Pi1 g x).
Proof.
 revert x. simple refine (Trunc_ind _ _). intro p.
 change (@tr 0 _ ((horizontal (point_eq f)(point_eq g))^ @ (ap (fun t=>f t@g t) p @ horizontal (point_eq f)(point_eq g)))=tr(
 ((point_eq f)^ @ (ap f p @ point_eq f)) @ ((point_eq g)^ @ (ap g p @ point_eq g)))). apply ap.
 rewrite on_paths. apply corrected.
Defined.
End Product.
End LoopCharacterProduct.
