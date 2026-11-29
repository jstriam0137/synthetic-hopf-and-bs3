Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.Spaces Require Import Int Finite.Fin Nat.Core.
From HoTT.WildCat Require Import Core.
Require Import ClassExtensionData.
Require DicyclicClassDetection RelativeClassSection RelativeDetection.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module DiagonalClassDetection.
Module D:=DicyclicClassDetection.DicyclicClassDetection.
Module S:=D.S.
Module P:=D.P.
Module C:=ClassExtensionData.ClassExtensionData.
Module L:=RelativeClassSection.RelativeClassSection.
Local Fixpoint pow (x:BinaryOctahedral.BinaryOctahedral.dic3)(n:nat):BinaryOctahedral.BinaryOctahedral.dic3 := match n with O=>mon_unit|S m=>x*pow x m end.
Local Definition raw (x:BinaryOctahedral.BinaryOctahedral.dic3)(n:nat):(pow x n).1=BinaryOctahedral.BinaryOctahedral.power x.1 n.
Proof. induction n;[reflexivity|exact (ap (BinaryOctahedral.BinaryOctahedral.multiply x.1) IHn)]. Defined.
Local Definition form (x:BinaryOctahedral.BinaryOctahedral.dic3):x=pow P.edge_d (fin_to_nat (fst(snd x.1)))*
  pow P.diagonal (4*fin_to_nat (fst x.1)+3*BinaryOctahedral.BinaryOctahedral.sign_index x.1)%nat.
Proof. apply path_sigma_hprop. exact (BinaryOctahedral.BinaryOctahedral.dic3_generators x @
  (ap011 BinaryOctahedral.BinaryOctahedral.multiply (raw P.edge_d _) (raw P.diagonal _))^). Defined.
Local Definition on_generators {G:Group}(f g:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 G)
  (di:f P.diagonal=g P.diagonal)(ed:f P.edge_d=g P.edge_d):forall x,f x=g x.
Proof.
  assert (p:forall x n,f x=g x->f (pow x n)=g (pow x n)).
  { intros x n h;induction n as [|m r]. 1:exact (grp_homo_unit f @ (grp_homo_unit g)^).
    exact (grp_homo_op f _ _ @ ap011 (.*.) h r @ (grp_homo_op g _ _)^). }
  intro x. rewrite (form x),!grp_homo_op. exact (ap011 (.*.) (p _ _ ed) (p _ _ di)).
Defined.
Local Definition rev0:grp_conj P.edge_d P.diagonal*P.diagonal=mon_unit.
Proof. apply path_sigma_hprop. reflexivity. Defined.
Local Definition half0:(P.edge_d*P.edge_d)*inv(grp_pow P.diagonal 3%int)=mon_unit.
Proof. apply path_sigma_hprop. reflexivity. Defined.
Section Algebra.
Context (b:extension_data BinaryOctahedral.BinaryOctahedral.dic3).
Let q:=proj b. Let k:=vert b.
Context (x y:total b)(px:q x=P.diagonal)(py:q y=P.edge_d)(four:(y*y)*(y*y)=mon_unit).
Let e:=fiber_at_unit b (D.revword x y) (D.read_rev q x y P.diagonal P.edge_d px py @ rev0).
Let d:=fiber_at_unit b (D.halfword x y 3%int) (D.read_half q x y P.diagonal P.edge_d px py 3%int @ half0).
Let values:=D.value e.1 d.1.
Let w:=grp_homo_compose k values.
Local Definition first:values (1,0)%int=e.1.
Proof. change ((e.1*mon_unit)*mon_unit=e.1). rewrite !grp_unit_r. reflexivity. Defined.
Local Definition second:values (0,1)%int=d.1.
Proof. change (mon_unit*(d.1*mon_unit)=d.1). rewrite !grp_unit_r,grp_unit_l. reflexivity. Defined.
Local Definition lift:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 (total b).
Proof.
  apply (S.diagonal_hom w (fun u=>is_central b (values u)) x y).
  - exact (e.2^ @ ap k first^).
  - exact ((grp_inv_gV_g (y*y) (grp_pow x 3%int))^ @ ap (.*grp_pow x 3%int) (d.2^ @ ap k second^)).
  - exact four.
Defined.
Definition split_from_four:{h:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 (total b) & forall a,q(h a)=a}.
Proof.
  exists lift. apply (on_generators (grp_homo_compose q lift) (@grp_homo_id BinaryOctahedral.BinaryOctahedral.dic3)).
  - refine (ap q (P.dic3_diagonal _ _ _ _) @ grp_homo_op q _ x @ _).
    exact (ap (.*q x) (over_unit b _) @ grp_unit_l _ @ px).
  - exact (ap q (S.diagonal_edge _ _ _ _ _ _ _) @ py).
Defined.
End Algebra.
Local Definition g4:(BinaryOctahedral.BinaryOctahedral.common_generator*BinaryOctahedral.BinaryOctahedral.common_generator)*(BinaryOctahedral.BinaryOctahedral.common_generator*BinaryOctahedral.BinaryOctahedral.common_generator)=mon_unit.
Proof. apply path_sigma_hprop;reflexivity. Defined.
Definition null_if_restricted `{Univalence}:=
  RelativeDetection.RelativeDetection.detects BinaryOctahedral.BinaryOctahedral.common_dic3 BinaryOctahedral.BinaryOctahedral.common_generator P.diagonal g4 split_from_four.
End DiagonalClassDetection.
