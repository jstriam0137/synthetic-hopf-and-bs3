From HoTT Require Import Basics Types HSet Truncations HFiber.
From HoTT.Spaces Require Import Int Nat.Core Finite.Fin Finite.Finite.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
Require FrameFundamentalGroup.
Local Open Scope nat_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Section Order.
Context `{Funext} (G:Group)(h:GroupHomomorphism abgroup_Z G)(onto:forall g,merely(hfiber h g))
  (eight:merely(G<~>Fin 8)).
Local Definition c:=h 1%int.
Local Definition idx:=(Bool*Bool)%type.
Local Definition val (i:idx):G :=
 match i with (false,false)=>mon_unit|(false,true)=>c|(true,false)=>c*c|(true,true)=>c*(c*c) end.
Local Definition next (i:idx):idx :=
 match i with (false,false)=>(false,true)|(false,true)=>(true,false)|(true,false)=>(true,true)|(true,true)=>(false,false) end.
Local Definition prev (i:idx):idx :=
 match i with (false,true)=>(false,false)|(true,false)=>(false,true)|(true,true)=>(true,false)|(false,false)=>(true,true) end.
Local Definition back (i:idx):next(prev i)=i.
Proof. destruct i as [[|] [|]];reflexivity. Defined.
Context (four:(c*c)*(c*c)=mon_unit).
Local Definition advance (i:idx):c*val i=val (next i).
Proof. destruct i as [[|] [|]]; try reflexivity.
 - exact (grp_assoc c c (c*c) @ four).
 - apply grp_unit_r.
Defined.
Local Definition retreat (i:idx):val(prev i)=inv c*val i :=
  (grp_inv_V_gg c (val (prev i)))^ @ ap (fun y=>inv c*y) (advance (prev i) @ ap val (back i)).
Local Definition find_power (z:Int):{i:idx & val i=grp_pow c z}.
Proof.
  induction z as [|n ih|n ih] using Int_ind.
  - exact ((false,false);idpath).
  - destruct ih as [i p]. exists (next i).
    exact ((advance i)^ @ ap (fun t=>c*t) p @ (grp_pow_succ _ c)^).
  - destruct ih as [i p]. exists (prev i).
    exact (retreat i @ ap (fun t=>inv c*t) p @ (grp_pow_pred _ c)^).
Defined.
Local Definition power_formula (z:Int):h z=grp_pow c z :=
  ap h (abgroup_Z_ab_mul z 1%int @ int_mul_1_r z)^ @ grp_pow_natural h z 1%int.
Local Definition surj:IsSurjection val.
Proof. intro y. refine (contr_inhabited_hprop (merely (hfiber val y)) _).
  refine (Trunc_functor (-1) _ (onto y)). intros [z p]. pose (i:=find_power z).
  exact (i.1;i.2 @ (power_formula z)^ @ p).
Defined.
Definition fourth_nontrivial:Empty.
Proof.
  pose (fin:=FrameFundamentalGroup.FrameFundamentalGroup.bool_finite).
  pose (prod:=@finite_prod Bool Bool fin fin).
  assert (n:(8 <= @fcard idx prod)%nat) by exact (@geq_surj_finite idx G prod (Build_Finite G 8 eight) val surj).
  pose (k:=transport (fun m=>(8<=m)%nat) (@fcard_prod Bool Bool fin fin) n).
  pose (bad:=path_zero_leq_zero_r 4 (equiv_leq_succ 4 0 (equiv_leq_succ 5 1 (equiv_leq_succ 6 2 (equiv_leq_succ 7 3 k))))).
  discriminate bad.
Defined.
End Order.
