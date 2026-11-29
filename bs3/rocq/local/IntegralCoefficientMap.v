From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.Spaces Require Import Int.
From HoTT.WildCat Require Import Core.
Require Import BasedDoubleAction.
Require DoubleLoopRealization.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Section Integral.
Context `{Univalence}(X Y:pType)(cx:IsConnected (Tr 1) X)(tx:IsTrunc 2 X)(ty:IsTrunc 2 Y).
Local Notation GX:=(@LoopGroup (loops X)(@istrunc_paths X 1 tx _ _)).
Local Notation GY:=(@LoopGroup (loops Y)(@istrunc_paths Y 1 ty _ _)).
Context (i:GroupIsomorphism abgroup_Z GX).
Definition realize_coefficient (v:GY):
 {f:X->Y & {p:f(point X)=point Y & carry_second p (direct_action f _ (i 1%int))=v}}.
Proof.
 pose (h:=grp_homo_compose (@grp_pow_homo GY v)(grp_iso_inverse i)).
 destruct (DoubleLoopRealization.DoubleLoopRealization.realize X Y cx tx ty h) as [f beta].
 exists f,(point_eq f).
 refine (based_second_action f (point X) (point_eq f) _ @ beta (i 1%int) @ _).
 exact (ap (grp_pow_homo v) (eissect i 1%int) @ grp_unit_r v).
Defined.
End Integral.
