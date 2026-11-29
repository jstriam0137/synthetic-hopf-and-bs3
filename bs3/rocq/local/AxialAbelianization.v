Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet.
From HoTT.Spaces.Finite Require Import Fin.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import PointwiseAbelianMaps.
Require OctahedralAbelianization.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Module AxialAbelianization.
Module C := OctahedralAbelianization.OctahedralAbelianization.
Module R := C.R.
Local Definition a : BinaryOctahedral.BinaryOctahedral.q16 := (BinaryOctahedral.BinaryOctahedral.a;idpath).
Local Definition u : BinaryOctahedral.BinaryOctahedral.q16 := (BinaryOctahedral.BinaryOctahedral.u;idpath).
Local Fixpoint pow (x:BinaryOctahedral.BinaryOctahedral.q16) (n:nat) : BinaryOctahedral.BinaryOctahedral.q16 :=
  match n with O=>mon_unit | S k=>x*pow x k end.
Local Definition raw_pow (x:BinaryOctahedral.BinaryOctahedral.q16) (n:nat) : (pow x n).1 = BinaryOctahedral.BinaryOctahedral.power x.1 n.
Proof. induction n as [|k r]. 1: reflexivity. exact (ap (BinaryOctahedral.BinaryOctahedral.multiply x.1) r). Defined.
Local Definition normal (x:BinaryOctahedral.BinaryOctahedral.q16) :
  x = pow a (fin_to_nat (snd (snd x.1))) * pow u (fin_to_nat (fst (snd x.1))).
Proof. apply path_sigma_hprop. exact (BinaryOctahedral.BinaryOctahedral.q16_generators x @
  (ap011 BinaryOctahedral.BinaryOctahedral.multiply (raw_pow a _) (raw_pow u _))^). Defined.
Local Definition on_generators `{Funext} {G:Group} (f g:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 G)
  (p:f a=g a) (q:f u=g u) : f=g.
Proof.
  apply equiv_path_grouphomomorphism.
  assert (r : forall (x:BinaryOctahedral.BinaryOctahedral.q16) n, f x=g x -> f (pow x n)=g (pow x n)).
  { intros x n h. induction n as [|k ih].
    - exact (grp_homo_unit f @ (grp_homo_unit g)^).
    - exact (grp_homo_op f x (pow x k) @ ap011 (.*.) h ih @ (grp_homo_op g x (pow x k))^). }
  intro x. rewrite (normal x), !grp_homo_op. apply ap011; apply r; assumption.
Defined.
Local Definition a_square {A:AbGroup} (f:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 A) : f a*f a=mon_unit.
Proof. apply (C.involutive_image f u a). apply path_sigma_hprop. reflexivity. Defined.
Local Definition u_square {A:AbGroup} (f:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 A) : f u*f u=mon_unit.
Proof.
  assert (e:u*u=(a*a)*(a*a)) by (apply path_sigma_hprop; reflexivity).
  refine ((grp_homo_op f u u)^ @ ap f e @ grp_homo_op f (a*a) (a*a) @ _).
  rewrite (grp_homo_op f a a), (a_square f). apply grp_unit_l.
Defined.
Local Definition sign := R.sign_group.
Local Definition global := grp_homo_compose C.global_character (subgroup_incl BinaryOctahedral.BinaryOctahedral.q16).
Local Definition chars (A:AbGroup) := GroupHomomorphism sign A.
Local Definition combine {A:AbGroup} (fg:chars A * chars A) : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 A :=
  pointwise_product (grp_homo_compose (fst fg) R.axial_character) (grp_homo_compose (snd fg) global).
Local Definition separate {A:AbGroup} (f:GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 A) : chars A * chars A :=
  let x := C.from_sign (f a) (a_square f) in
  let y := C.from_sign (f u) (u_square f) in (C.hom_difference y x,x).
Local Definition signs_equal `{Funext} {A:AbGroup} (f g:chars A) (h:f false=g false) : f=g.
Proof. apply equiv_path_grouphomomorphism. intros [|]; [exact (grp_homo_unit f @ (grp_homo_unit g)^)|exact h]. Defined.

(** Restricting the sign of the axis and the sign of the global rotation
    supplies all abelian characters of the axial stabilizer, uniquely. *)
Definition axial_characters `{Funext} (A:AbGroup) : (chars A * chars A) <~> GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 A.
Proof.
  refine (equiv_adjointify combine separate _ _).
  - intro f. apply on_generators.
    + change ((mon_unit * inv mon_unit)*f a=f a). rewrite grp_inv_unit, grp_unit_l. apply grp_unit_l.
    + change ((f u*inv (f a))*f a=f u). apply grp_inv_gV_g.
  - intros [x y]. apply path_prod; apply signs_equal.
    + change ((x false*y false)*inv (x true*y false)=x false).
      rewrite (grp_homo_unit x), grp_unit_l. apply grp_inv_gg_V.
    + change (x true*y false=y false). rewrite (grp_homo_unit x). apply grp_unit_l.
Defined.
End AxialAbelianization.
