Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
Require Import PointwiseAbelianMaps.
Require AxialAbelianization.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

Module OrbitCharacterSpan.
Module X := AxialAbelianization.AxialAbelianization.
Module C := X.C.
Module R := C.R.
Section Span.
Context `{Funext} (A:AbGroup).
Local Notation hom := (fun G:Group=>GroupHomomorphism G A).
Definition compatible := {p:hom BinaryOctahedral.BinaryOctahedral.q16 * hom BinaryOctahedral.BinaryOctahedral.dic3 &
  forall x:BinaryOctahedral.BinaryOctahedral.common, fst p (BinaryOctahedral.BinaryOctahedral.common_q16 x)=snd p (BinaryOctahedral.BinaryOctahedral.common_dic3 x)}.
Local Definition restrict (p:hom R.sign_group * hom BinaryOctahedral.BinaryOctahedral.group) : compatible.
Proof.
  destruct p as [s g]. unshelve eexists.
  - exact (pointwise_product (grp_homo_compose s R.axial_character) (grp_homo_compose g (subgroup_incl BinaryOctahedral.BinaryOctahedral.q16)),
       pointwise_product (grp_homo_compose s R.diagonal_character) (grp_homo_compose g (subgroup_incl BinaryOctahedral.BinaryOctahedral.dic3))).
  - intro x. exact (ap (fun t=>s t * g x.1) (R.signs_agree x)).
Defined.
Local Definition first : compatible -> hom BinaryOctahedral.BinaryOctahedral.q16 := fun p=>fst p.1.
Local Definition extend (f:hom BinaryOctahedral.BinaryOctahedral.q16) : compatible :=
  ((f,C.C.extend_common (grp_homo_compose f BinaryOctahedral.BinaryOctahedral.common_q16));
   fun x=>(C.C.extension_restricts (grp_homo_compose f BinaryOctahedral.BinaryOctahedral.common_q16) x)^).
Local Definition first_equiv : IsEquiv first.
Proof.
  refine (isequiv_adjointify first extend (fun _=>1) _).
  intros [[f g] e]. apply path_sigma_hprop,path_prod; [reflexivity|].
  refine (ap C.C.extend_common _ @ eisretr (C.diagonal_characters A) g).
  apply equiv_path_grouphomomorphism. exact e.
Defined.
Definition orbit_character_restriction : (hom R.sign_group * hom BinaryOctahedral.BinaryOctahedral.group) <~> compatible.
Proof.
  refine (Build_Equiv _ _ restrict _).
  pose (source := equiv_functor_prod' (equiv_idmap : hom R.sign_group <~> hom R.sign_group)
    (C.global_characters A)).
  apply (@cancelR_isequiv _ _ _ source restrict _).
  apply (@cancelL_isequiv _ _ _ first (restrict o source) first_equiv).
  refine (@isequiv_homotopic _ _ (@X.combine A) _ (equiv_isequiv (X.axial_characters A)) _).
  intros [x y]. apply equiv_path_grouphomomorphism. reflexivity.
Defined.
End Span.
End OrbitCharacterSpan.
