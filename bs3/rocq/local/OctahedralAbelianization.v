From HoTT Require Import Basics Types HSet.
From HoTT.Spaces.Finite Require Import Fin.
From HoTT.Spaces.Nat Require Import Core.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import PointwiseAbelianMaps.
Require BinaryOctahedral OctahedralAction OctahedralRelations OrbitCharacters.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Module OctahedralAbelianization.
Module O := OctahedralAction.OctahedralAction.
Module R := OctahedralRelations.OctahedralRelations.
Module C := OrbitCharacters.OrbitCharacters.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.
Local Fixpoint even (n : nat) : Bool := match n with O => true | S k => negb (even k) end.
Local Definition parity (g : BinaryOctahedral.BinaryOctahedral.form) := even ((fin_to_nat (snd (snd g)) + fin_to_nat (fst (snd g)))%nat).
Local Definition parity_multiplication : BinaryOctahedral.BinaryOctahedral.all_forms (fun g => BinaryOctahedral.BinaryOctahedral.all_forms
  (fun h => BinaryOctahedral.BinaryOctahedral.eqb (parity (BinaryOctahedral.BinaryOctahedral.multiply g h)) (R.times (parity g) (parity h)))) = true.
Proof. reflexivity. Qed.
Definition global_character : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group R.sign_group.
Proof.
  snapply (@Build_GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group R.sign_group parity). intros g h.
  exact (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ (BinaryOctahedral.BinaryOctahedral.all_forms_sound _ (BinaryOctahedral.BinaryOctahedral.all_forms_sound _ parity_multiplication g) h)).
Defined.

Local Definition conjugation_in_abelian (A : AbGroup) (u x : A) :
  (u * x) * inv u = x.
Proof. rewrite (abgroup_commutative A u x). apply grp_inv_gg_V. Defined.
Local Definition involutive_image {G : Group} {A : AbGroup} (f : GroupHomomorphism G A) (u x : G)
  (h : (u*x)*inv u = inv x) : f x * f x = mon_unit.
Proof.
  pose proof (ap f h) as e. rewrite !grp_homo_op, !grp_homo_inv, conjugation_in_abelian in e.
  exact (ap (fun y => f x * y) e @ grp_inv_r (f x)).
Defined.
Local Definition from_sign {G : Group} (x : G) (square : x*x = mon_unit) :
  GroupHomomorphism R.sign_group G.
Proof.
  refine (@Build_GroupHomomorphism R.sign_group G (fun b : Bool => if b then (@mon_unit G _) else x) _).
  intros [|] [|]; cbn.
  - symmetry. apply grp_unit_l.
  - symmetry. apply grp_unit_l.
  - symmetry. apply grp_unit_r.
  - symmetry. exact square.
Defined.
Local Definition read_sign {A : AbGroup} (f : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group A) :=
  from_sign (f BinaryOctahedral.BinaryOctahedral.a) (involutive_image f BinaryOctahedral.BinaryOctahedral.u BinaryOctahedral.BinaryOctahedral.a idpath).
Local Definition hom_difference {G : Group} {A : AbGroup} (f g : GroupHomomorphism G A) :
  GroupHomomorphism G A := pointwise_product f (pointwise_inverse g).
Local Definition difference_zero {G : Group} {A : AbGroup} (f g : GroupHomomorphism G A) (x:G) :
  hom_difference f g x = mon_unit -> f x = g x.
Proof.
  intro h. exact ((grp_inv_gV_g (f x) (g x))^ @ ap (fun y => y*g x) h @ grp_unit_l (g x)).
Defined.

Definition global_characters `{Funext} (A : AbGroup) :
  GroupHomomorphism R.sign_group A <~> GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group A.
Proof.
  refine (equiv_adjointify (fun f => grp_homo_compose f global_character) read_sign _ _).
  - intro f. apply equiv_path_grouphomomorphism. intro g.
    set (k := grp_homo_compose (read_sign f) global_character).
    apply (difference_zero k f).
    exact (R.quarter_turn_normally_generates (hom_difference k f) (grp_inv_r (f BinaryOctahedral.BinaryOctahedral.a)) g).
  - intro f. apply equiv_path_grouphomomorphism. intros [|]; [exact (grp_homo_unit f)^|reflexivity].
Defined.

(** Projection of the diagonal stabilizer onto its four-element
    subgroup is universal for abelian characters. Its third-order
    generator is already a commutator inside the stabilizer. *)
Local Definition c3 : BinaryOctahedral.BinaryOctahedral.dic3 := (BinaryOctahedral.BinaryOctahedral.c;idpath).
Local Definition u3 : BinaryOctahedral.BinaryOctahedral.dic3 := (BinaryOctahedral.BinaryOctahedral.u;idpath).
Local Definition commutator {G : Group} (u v : G) := ((u*v)*inv u)*inv v.
Local Definition commutes_away {G : Group} {A : AbGroup} (f : GroupHomomorphism G A) (u v : G) :
  f (commutator u v) = mon_unit.
Proof. unfold commutator. rewrite !grp_homo_op, !grp_homo_inv, conjugation_in_abelian. apply grp_inv_r. Defined.
Local Definition c3_word : c3 = commutator u3 c3.
Proof. apply path_sigma_hprop. reflexivity. Defined.
Local Definition embed3 := BinaryOctahedral.BinaryOctahedral.common_dic3.
Local Definition third_power (g:BinaryOctahedral.BinaryOctahedral.dic3) : BinaryOctahedral.BinaryOctahedral.dic3 :=
  match fin_to_nat (fst g.1) with O => mon_unit | S O => c3 | _ => c3*c3 end.
Local Definition raw_third (g : BinaryOctahedral.BinaryOctahedral.form) : BinaryOctahedral.BinaryOctahedral.form :=
  match fin_to_nat (fst g) with O => BinaryOctahedral.BinaryOctahedral.identity | S O => BinaryOctahedral.BinaryOctahedral.c | _ => BinaryOctahedral.BinaryOctahedral.multiply BinaryOctahedral.BinaryOctahedral.c BinaryOctahedral.BinaryOctahedral.c end.
Local Definition third_value (g:BinaryOctahedral.BinaryOctahedral.dic3) : (third_power g).1 = raw_third g.1.
Proof. unfold third_power,raw_third. destruct (fin_to_nat (fst g.1)) as [|[|n]]; reflexivity. Defined.
Local Definition erase_cycle (g : BinaryOctahedral.BinaryOctahedral.form) : g = BinaryOctahedral.BinaryOctahedral.multiply (C.strip_third g) (raw_third g).
Proof.
  refine (BinaryOctahedral.BinaryOctahedral.normal_form g @ ap011 BinaryOctahedral.BinaryOctahedral.multiply _ _).
  - pose proof (BinaryOctahedral.BinaryOctahedral.normal_form (C.strip_third g)) as e.
    refine (_ @ e^).
    exact (@grp_unit_r BinaryOctahedral.BinaryOctahedral.group (BinaryOctahedral.BinaryOctahedral.multiply (BinaryOctahedral.BinaryOctahedral.power BinaryOctahedral.BinaryOctahedral.a (fin_to_nat (snd (snd g))))
       (BinaryOctahedral.BinaryOctahedral.power BinaryOctahedral.BinaryOctahedral.u (fin_to_nat (fst (snd g))))))^.
  - destruct g as [t l]. destruct t as [[[[ ]|[]]|[]]|[]]; reflexivity.
Qed.
Local Definition reduce_third (g:BinaryOctahedral.BinaryOctahedral.dic3) : g = embed3 (C.diagonal_retract g) * third_power g.
Proof.
  apply path_sigma_hprop. exact (erase_cycle g.1 @ ap (BinaryOctahedral.BinaryOctahedral.multiply (C.strip_third g.1)) (third_value g)^).
Defined.
Definition diagonal_characters `{Funext} (A : AbGroup) :
  GroupHomomorphism BinaryOctahedral.BinaryOctahedral.common A <~> GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 A.
Proof.
  refine (equiv_adjointify C.extend_common (fun f => grp_homo_compose f embed3) _ _).
  - intro f. apply equiv_path_grouphomomorphism. intro g.
    assert (q : f c3 = mon_unit) by exact (ap f c3_word @ commutes_away f u3 c3).
    assert (v : f (third_power g) = mon_unit).
    { unfold third_power. destruct (fin_to_nat (fst g.1)) as [|[|k]]; [apply grp_homo_unit|exact q|].
      rewrite grp_homo_op, q. apply grp_unit_l. }
    symmetry. refine (ap f (reduce_third g) @ grp_homo_op f _ _ @ _). rewrite v. apply grp_unit_r.
  - intro f. apply equiv_path_grouphomomorphism. exact (C.extension_restricts f).
Defined.
End OctahedralAbelianization.
