From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Spaces Require Import Int Nat.Core Finite.Fin Finite.Finite.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
Require FrameFundamentalGroup.
Local Open Scope nat_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Section Four.
Context `{Funext} (G:Group)(h:GroupHomomorphism abgroup_Z G)(onto:forall g,merely(hfiber h g))
 (four:merely(G<~>Fin 4)).
Local Definition u:=h 1%int.
Context (square:u*u=mon_unit).
Local Definition val (b:Bool):G:=if b then u else mon_unit.
Local Definition advance (b:Bool):u*val b=val(negb b).
Proof. destruct b; [exact square|apply grp_unit_r]. Defined.
Local Definition find_power (z:Int):{b:Bool & val b=grp_pow u z}.
Proof.
 induction z as [|n ih|n ih] using Int_ind.
 - exact (false;idpath).
 - destruct ih as [b e]. exists (negb b). exact ((advance b)^ @ ap (fun x=>u*x) e @ (grp_pow_succ _ u)^).
 - destruct ih as [b e]. exists (negb b).
   refine ((grp_inv_V_gg u (val (negb b)))^ @ _ @ (grp_pow_pred _ u)^).
   apply (ap (fun x=>inv u*x)). refine (advance (negb b) @ _ @ e).
   destruct b;reflexivity.
Defined.
Definition square_nontrivial:Empty.
Proof.
 pose (fin:=FrameFundamentalGroup.FrameFundamentalGroup.bool_finite).
 assert (sur:IsSurjection val).
 { intro y. refine (contr_inhabited_hprop (merely (hfiber val y)) _).
   refine (Trunc_functor (-1) _ (onto y)). intros [z p].
   pose (b:=find_power z). exists b.1.
   exact (b.2 @ (grp_pow_natural h z 1%int)^ @ ap h (abgroup_Z_ab_mul z 1%int @ int_mul_1_r z) @ p). }
 pose (n:=@geq_surj_finite Bool G fin (Build_Finite G 4 four) val sur).
 assert (k:(4<=2)%nat) by exact n.
 pose (bad:=path_zero_leq_zero_r 2 (equiv_leq_succ 2 0 (equiv_leq_succ 3 1 k))). discriminate bad.
Defined.
End Four.
