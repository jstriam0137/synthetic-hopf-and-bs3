From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import CoverLoopCount WindingPushout.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Section Cover.
Context `{Univalence} {X:Type}(F:X->Type)(s:forall x,IsHSet(F x))(x:X)(u:F x).
Local Definition y:sig F:=(x;u).
Local Definition endpoint (p:x=x):F x:=transport F p u.
Definition monodromy:Pi1 [X,x]->F x:= @Trunc_rec 0 (x=x) (F x) (s x) endpoint.
Definition inclusion:=WindingPushout.group_action_on_paths (@pr1 X F) y.
Definition stabilizer:Pi1 [sig F,y]<~>hfiber monodromy u :=
  @truncated_fiber _ (x=x) (F x) (s x) endpoint u oE
   equiv_O_functor (Tr 0) (equiv_path_sigma F y y)^-1%equiv.
Local Definition projection_agrees (g:Pi1 [sig F,y]):(stabilizer g).1=inclusion g.
Proof. revert g. simple refine (Trunc_ind _ _). intro p. reflexivity. Defined.
Definition cover_pi_injective (g h:Pi1 [sig F,y])(p:inclusion g=inclusion h):g=h.
Proof. apply (equiv_inj stabilizer),path_sigma_hprop.
 exact (projection_agrees g @ p @ (projection_agrees h)^).
Defined.
Definition cover_pi_lift (g:Pi1 [X,x])(fixed:monodromy g=u):hfiber inclusion g.
Proof. exists (stabilizer^-1 (g;fixed)).
 exact ((projection_agrees _)^ @ ap pr1 (eisretr stabilizer (g;fixed))).
Defined.
Definition cover_pi_fixes (g:Pi1 [sig F,y]):monodromy (inclusion g)=u :=
  ap monodromy (projection_agrees g)^ @ (stabilizer g).2.
End Cover.
