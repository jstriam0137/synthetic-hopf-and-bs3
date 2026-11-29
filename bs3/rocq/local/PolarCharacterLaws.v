From HoTT Require Import Basics Types HSet Truncations HFiber Pointed.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import UniversalAxis PolarSignDetection PolarLoopLifting WindingPushout CoverLoopFunctor.
Require Import ProjectivePlane.
Require PlaneCofiber.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Unset Universe Minimization ToSet.
Local Notation pi_map:=WindingPushout.group_action_on_paths.
Section Detection.
Context `{Univalence}{P S:Type}{sign:P->S}
 (detect:forall w (p q:w=w),ap sign p=ap sign q -> @tr 0 _ p=tr q).
Definition map_onto_from_labels {A:Type}(u:A->P)(c:IsConnMap (Tr 0) (sign o u))
 (a:A)(g:Pi1 [P,u a]):merely (hfiber (pi_map u a) g).
Proof.
 revert g. simple refine (Trunc_ind _ _). intro p.
 pose (sur:=@isconnmap_ap_isconnmap _ (-1) _ _ (sign o u) c a a).
 simple refine (Trunc_rec _ (@center _ (sur (ap sign p)))). intros [s t].
 apply tr. exists (tr s). exact (detect _ _ _ ((ap_compose u sign s)^ @ t)).
Defined.
Definition map_kills_from_labels {A:Type}(u:A->P)(a:A)
 (zero:forall p:a=a,ap sign (ap u p)=1)(g:Pi1 [A,a]):pi_map u a g=mon_unit.
Proof. revert g. simple refine (Trunc_ind _ _). intro p. exact (detect (u a) (ap u p) 1 (zero p)). Defined.
End Detection.
Definition polar_map_onto `{Univalence}:=@map_onto_from_labels H _ _ _ (@polar_loop_equality H).
Definition polar_map_kills `{Univalence}:=@map_kills_from_labels _ _ _ (@polar_loop_equality H).
Section After.
Context `{Funext}{A P T:Type}(u:A->P)(e:P<~>T)(a:A).
Definition post_map_onto (onto:forall g,merely (hfiber (pi_map u a) g))
 (g:Pi1[T,e(u a)]):merely(hfiber (pi_map (e o u) a) g).
Proof.
 pose (rho:=pi_map e (u a)). pose (i:=Build_Equiv _ _ rho (pi_equiv_on_classes e (u a))).
 refine (Trunc_functor (-1) _ (onto (i^-1 g))). intros [s k].
 exact (s;(pi_compose_on_classes u e a s)^ @ ap rho k @ eisretr i g).
Defined.
End After.
Definition labeled_paths `{Univalence}{A:Type}(f:A->two_point_sets)(s:forall a,(f a).1)
 (a:A)(p:a=a):ap f p=1.
Proof.
 pose (choose:=fun x=>(f x;s x):sig PlaneCofiber.U).
 exact (ap_compose choose pr1 p @ ap (ap pr1) (@path2_contr _ PlaneCofiber.marked_contr _ _ (ap choose p) 1)).
Defined.
