Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import Z AbelianGroup.
From HoTT.Spaces Require Import Int.
Require Import DicyclicPresentation CentralShifts CentralWordPaths.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module DicyclicCorrections.
Module P := DicyclicPresentation.DicyclicPresentation.
Section Corrections.
Context {V G:Group}(k:GroupHomomorphism V G)(cen:forall u g,k u*g=g*k u).
Local Definition inverse_weight {u:V}{g h:G}(p:weighted k u g h):
  weighted k (inv u) (inv g) (inv h).
Proof.
  unfold weighted in *. rewrite p,grp_inv_op,<-grp_homo_inv. symmetry;apply cen.
Defined.
Local Definition power_weight {u:V}{g h:G}(p:weighted k u g h)(n:Int):
  weighted k (grp_pow u n) (grp_pow g n) (grp_pow h n).
Proof.
  unfold weighted in *. rewrite p, (grp_pow_mul n _ _ (cen u h)).
  exact (ap (.* grp_pow h n) (grp_pow_natural k n u)^).
Defined.
Context (x y:G)(n:Int)(e d s t:V)
  (rev:grp_conj y x*x=k e)(hyp:y*y=k d*grp_pow x n).
Local Notation xx := (k s*x).
Local Notation yy := (k t*y).
Local Notation mul := (weight_product k cen).
Local Definition ax:weighted k s xx x:=idpath.
Local Definition ay:weighted k t yy y:=idpath.
Definition corrected_rev (r:k (((t*s)*inv t*s)*e)=mon_unit) : grp_conj yy xx=inv xx.
Proof.
  apply (grp_cancelR xx)^-1. refine (_ @ (grp_inv_l xx)^).
  pose (p:=mul (mul (mul ay ax) (inverse_weight ay)) ax).
  exact (p @ ap (k (((t*s)*inv t)*s) *.) rev @ (grp_homo_op k _ _)^ @ r).
Defined.
Definition corrected_half (r:k (grp_pow s n)=k ((t*t)*d)):grp_pow xx n=yy*yy.
Proof.
  refine (power_weight ax n @ ap (.* grp_pow x n) r @ _).
  symmetry. exact (weight_cat k (mul ay ay) hyp).
Defined.
End Corrections.

Definition lattice:=grp_prod abgroup_Z abgroup_Z.
Section Quaternion.
Context {G:Group}(k:GroupHomomorphism lattice G)(cen:forall u g,k u*g=g*k u)(x y:G)
  (rev:grp_conj y x*x=k (2,0)%int)(hyp:y*y=k (0,2)%int*grp_pow x 4%int).
Local Notation s:=((-1,0)%int:lattice).
Local Notation t:=((-2,-1)%int:lattice).
Definition quaternion_hom: GroupHomomorphism BinaryOctahedral.BinaryOctahedral.q16 G.
Proof.
  apply (P.q16_hom (k s*x) (k t*y)).
  - apply (corrected_half k cen x y 4%int (0,2)%int s t hyp). reflexivity.
  - apply (corrected_rev k cen x y (2,0)%int s t rev). exact (grp_homo_unit k).
Defined.
End Quaternion.
Local Definition fixed_by_conjugation {G:Group}(a b:G)(comm:a*b=b*a):grp_conj a b=b :=
  ap (.* inv a) comm @ grp_inv_gg_V b a.
Section Dicyclic.
Context {G:Group}(k:GroupHomomorphism lattice G)(cen:forall u g,k u*g=g*k u)(x y:G).
Local Notation e:=((1,0)%int:lattice).
Local Notation d:=((0,1)%int:lattice).
Local Notation rho:=((3,2)%int:lattice).
Local Notation s:=((1,1)%int:lattice).
Local Notation t:=((0,0)%int:lattice).
Local Notation cube:=(grp_pow x 3%int).
Context (rev:grp_conj y x*x=k e)(hyp:y*y=k d*cube)(y4:(y*y)*(y*y)=mon_unit).
Local Definition conj_x:weighted k e (grp_conj y x) (inv x):=
  (grp_inv_gg_V (grp_conj y x) x)^ @ ap (.*inv x) rev.
Local Definition conj_cube:grp_conj y cube=k (3,0)%int*inv cube.
Proof.
  refine (grp_pow_natural (grp_conj y) 3%int x @ power_weight k cen conj_x 3%int @ _).
  apply (ap (k (3,0)%int *.)). exact ((grp_pow_neg 3%int x)^ @ grp_pow_neg_inv 3%int x).
Defined.
Local Definition xsix:cube*cube=k (3,0)%int.
Proof.
  assert (cc:cube=k (3,0)%int*inv cube).
  { apply (grp_cancelL (k d))^-1.
    refine (hyp^ @ (fixed_by_conjugation y (y*y) (grp_assoc y y y))^ @ ap (grp_conj y) hyp @
      grp_homo_op (grp_conj y) _ _ @ _).
    exact (ap011 (.*.) (fixed_by_conjugation y (k d) (cen d y)^) conj_cube). }
  exact (ap (.*cube) cc @ grp_inv_gV_g (k (3,0)%int) cube).
Defined.
Local Definition dicyclic_relation:k rho=mon_unit.
Proof.
  refine (_ @ y4). symmetry.
  exact (weight_product k cen hyp hyp @ ap (k (d*d) *.) xsix @ (grp_homo_op k _ _)^).
Defined.
Definition diagonal_hom : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.dic3 G.
Proof.
  apply (P.dic3_hom (k s*x) (k t*y)).
  - apply (corrected_half k cen x y 3%int d s t hyp).
    exact (equal_coefficients k rho (grp_pow s 3%int) ((t*t)*d) dicyclic_relation idpath).
  - apply (corrected_rev k cen x y e s t rev). exact dicyclic_relation.
Defined.
Definition diagonal_edge:diagonal_hom P.edge_d=y :=
  P.dic3_edge _ _ _ _ @ ap (.*y) (grp_homo_unit k) @ grp_unit_l y.
End Dicyclic.
End DicyclicCorrections.
