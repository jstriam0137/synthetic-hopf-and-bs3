(** Pointwise operations on homomorphisms into an abelian group.
    These two definitions use the biproduct and negation maps from Coq-HoTT,
    as in [HoTT.Algebra.AbGroups.AbHom]. *)

From HoTT Require Import Basics.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Biproduct.

Definition pointwise_product {A : Group} {B : AbGroup}
  (f g : GroupHomomorphism A B) : GroupHomomorphism A B
  := grp_homo_compose ab_codiagonal (grp_prod_corec f g).

Definition pointwise_inverse {A : Group} {B : AbGroup}
  (f : GroupHomomorphism A B) : GroupHomomorphism A B
  := grp_homo_compose ab_homo_negation f.
