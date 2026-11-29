From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Spaces Require Import Int.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require BinaryOctahedral OctahedralAction OctahedralRelations.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Module OrbitCharacters.
Module OA := OctahedralAction.OctahedralAction.
Local Existing Instance BinaryOctahedral.BinaryOctahedral.decidable_product.

(** The normal subgroup of order three in the diagonal stabilizer can
    be discarded. This gives an actual retraction onto the common
    stabilizer, and hence extensions for characters with any target. *)
Local Definition strip_third (g : BinaryOctahedral.BinaryOctahedral.form) : BinaryOctahedral.BinaryOctahedral.form := (fst BinaryOctahedral.BinaryOctahedral.identity,snd g).
Local Definition strip_membership (g : BinaryOctahedral.BinaryOctahedral.dic3) : BinaryOctahedral.BinaryOctahedral.common (strip_third g.1) :=
  (idpath,g.2).
Local Definition strip_product : BinaryOctahedral.BinaryOctahedral.all_forms (fun g => BinaryOctahedral.BinaryOctahedral.all_forms (fun h =>
  implb (BinaryOctahedral.BinaryOctahedral.dic3_member g) (implb (BinaryOctahedral.BinaryOctahedral.dic3_member h)
   (BinaryOctahedral.BinaryOctahedral.eqb (strip_third (BinaryOctahedral.BinaryOctahedral.multiply g h)) (BinaryOctahedral.BinaryOctahedral.multiply (strip_third g) (strip_third h)))))) = true.
Proof. reflexivity. Qed.
Definition diagonal_retract : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 BinaryOctahedral.BinaryOctahedral.common.
Proof.
  snapply (@Build_GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 BinaryOctahedral.BinaryOctahedral.common (fun x => (strip_third x.1;strip_membership x))).
  intros g h. apply path_sigma_hprop, BinaryOctahedral.BinaryOctahedral.eqb_sound.
  pose proof (BinaryOctahedral.BinaryOctahedral.all_forms_sound _ (BinaryOctahedral.BinaryOctahedral.all_forms_sound _ strip_product g.1) h.1) as e.
  exact (fst (@implb_impl _ _) (fst (@implb_impl _ _) e g.2) h.2).
Defined.
Definition retracts_common (a : BinaryOctahedral.BinaryOctahedral.common) : diagonal_retract (BinaryOctahedral.BinaryOctahedral.common_dic3 a) = a.
Proof.
  apply path_sigma_hprop. unfold strip_third. destruct a as [[t s] [q d]].
  exact (ap (fun x => (x,s)) (BinaryOctahedral.BinaryOctahedral.eqb_sound _ _ q)^).
Defined.
Definition extend_common {A : Group} (f : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.common A) :=
  grp_homo_compose f diagonal_retract.
Definition extension_restricts {A : Group} (f : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.common A) :
  extend_common f o BinaryOctahedral.BinaryOctahedral.common_dic3 == f := fun a => ap f (retracts_common a).

(** The top-dimensional maps of degrees 3, 4 and 12 have a split
    exact coefficient sequence. Consecutive integers give the
    splitting equally for coefficients with torsion. *)
Section Degrees.
Context (A : AbGroup).
Local Open Scope mc_mult_scope.
Local Definition thrice := ab_mul (A:=A) 3%int.
Local Definition four (x : A) := x * thrice x.
Definition degree_restriction (x : A) := (thrice x,four x).
Definition degree_difference (u : A*A) : A := four (fst u) * inv (thrice (snd u)).
Definition degree_recover (u : A*A) : A := inv (fst u) * snd u.
Local Definition add_three : (A*A)%type <~> (A*A)%type.
Proof.
  snapply equiv_adjointify.
  - intros [x y]. exact (x,thrice x * y).
  - intros [x z]. exact (x,inv (thrice x) * z).
  - intros [x y]. apply path_prod; [reflexivity|apply grp_inv_g_Vg].
  - intros [x y]. apply path_prod; [reflexivity|apply grp_inv_V_gg].
Defined.
Local Definition add_one : (A*A)%type <~> (A*A)%type.
Proof.
  snapply equiv_adjointify.
  - intros [x z]. exact (z,z*x).
  - intros [u v]. exact (inv u * v,u).
  - intros [x y]. apply path_prod; [reflexivity|apply grp_inv_g_Vg].
  - intros [x y]. apply path_prod; [apply grp_inv_V_gg|reflexivity].
Defined.
Definition degree_basis := add_one oE add_three.
Definition restriction_column (x : A) : degree_basis (x,mon_unit) = degree_restriction x.
Proof. change ((thrice x * mon_unit,(thrice x * mon_unit)*x) = (thrice x,x*thrice x)).
  rewrite grp_unit_r. exact (ap (fun y : A => (thrice x,y)) (abgroup_commutative A (thrice x) x)). Defined.
Definition difference_row (z : (A*A)%type) : snd (degree_basis^-1 z) = degree_difference z.
Proof.
  destruct z as [u v]. change (inv (thrice (inv u * v)) * u = (u*thrice u)*inv (thrice v)).
  rewrite (grp_homo_op thrice), (grp_homo_inv thrice), grp_inv_op, grp_inv_inv.
  rewrite (commutativity (inv (thrice v) * thrice u) u), (commutativity (inv (thrice v)) (thrice u)).
  apply grp_assoc.
Defined.
Definition degree_exact (z : (A*A)%type) (h : degree_difference z = mon_unit) :
  degree_restriction (degree_recover z) = z.
Proof.
  refine ((restriction_column _)^%path @ _ @ eisretr degree_basis z).
  apply (ap degree_basis), path_prod; [destruct z; reflexivity|].
  exact ((difference_row z @ h)^%path).
Defined.
Definition degree_split (x : A) : degree_difference (x,x) = x.
Proof. unfold degree_difference, four. apply grp_inv_gg_V. Defined.
End Degrees.
End OrbitCharacters.
