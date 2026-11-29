From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import CoverStabilizer WindingPushout.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Notation pi_map:=WindingPushout.group_action_on_paths.
Definition pi_compose_on_classes {X Y Z:Type}(f:X->Y)(g:Y->Z)(x:X)(p:Pi1[X,x]):
  pi_map g (f x) (pi_map f x p)=pi_map (g o f) x p.
Proof. revert p. simple refine (Trunc_ind _ _). intro p. exact (ap tr (ap_compose f g p)^). Defined.
Definition pi_equiv_on_classes `{Funext}{X Y:Type}(e:X<~>Y)(x:X):
  IsEquiv (pi_map e x).
Proof. change (IsEquiv (Trunc_functor 0 (@ap X Y e x x))).
 exact (equiv_isequiv (equiv_O_functor (Tr 0) (equiv_ap e x x))).
Defined.
Definition pi_injective_for_cover `{Univalence}{X Y:Type}(f:X->Y)(s:IsTruncMap 0 f)
 (x:X)(p q:Pi1[X,x])(same:pi_map f x p=pi_map f x q):p=q.
Proof.
 pose (e:=equiv_fibration_replacement f). pose (j:=pi_map e x).
 apply (@equiv_inj _ _ j (pi_equiv_on_classes e x)).
 apply (cover_pi_injective (hfiber f) s (f x) (x;1)).
 exact (pi_compose_on_classes e pr1 x p @ same @ (pi_compose_on_classes e pr1 x q)^).
Defined.
