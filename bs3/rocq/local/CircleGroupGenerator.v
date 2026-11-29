From HoTT Require Import Basics Types HSet Truncations HFiber Pointed.
From HoTT.Spaces Require Import Circle Int.
From HoTT.WildCat Require Import Core Equiv.
From HoTT.Homotopy Require Import HomotopyGroup PinSn.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
Require Import WindingPushout.
Local Open Scope pointed_scope.
Local Open Scope wc_iso_scope.
Local Open Scope path_scope.

Definition cyclic_loop_presentation (X:Type)(x:X) := merely
  {h:GroupHomomorphism abgroup_Z (Pi1 [X,x]) & forall g,merely (hfiber h g)}.
Definition circle_generates_at `{Univalence} {X:Type} (f:Circle->X)(c:IsConnMap (Tr 0) f)
  (x:X):cyclic_loop_presentation X x.
Proof.
  pose proof (@merely_isconnected (-1) _ (c x)) as y. strip_truncations. destruct y as [z p]. destruct p.
  pose proof (merely_path_is0connected Circle base z) as q. strip_truncations. destruct q.
  pose (h:=WindingPushout.group_action_on_paths f base).
  pose (i:=pi1_circle^-1$ : GroupIsomorphism abgroup_Z (Pi1 [Circle,base])).
  apply tr. exists (grp_homo_compose h i). simple refine (Trunc_ind _ _). intro l.
  pose (s:=@isconnmap_ap_isconnmap _ (-1) _ _ f c base base).
  simple refine (Trunc_functor (-1) _ (@center _ (s l))). intros [k e].
  exists ((equiv_groupisomorphism i)^-1 (tr k)).
  exact (ap h (eisretr (equiv_groupisomorphism i) (tr k)) @ ap tr e).
Defined.
