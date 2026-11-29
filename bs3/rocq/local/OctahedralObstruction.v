From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Spaces Require Import Int.
Require Import OctahedralSchur CentralWordPaths CentralShifts.
Require TriangleRewriting BinaryOctahedral.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** A fourth central coordinate is a proposed half of the discrepancy
    (ac)^2/z. The integral relation among the other three discrepancies
    gives explicit corrections of both generators. *)
Definition correction_group:=grp_prod defect_group abgroup_Z.
Section Correction.
Context {G:Group}(k:GroupHomomorphism correction_group G)
 (cen:forall v g,k v*g=g*k v)(a c z:G).
Local Notation d:=(((1,(0,0)),0)%int:correction_group).
Local Notation e:=(((0,(1,0)),0)%int:correction_group).
Local Notation f:=(((0,(0,1)),0)%int:correction_group).
Local Notation rho:=(((-8,(12,3)),0)%int:correction_group).
Local Notation sigma:=(((0,(1,0)),-2)%int:correction_group).
Context (a4:(a*a)*(a*a)=z)(c3:(c*c)*c=k d)(ac2:(a*c)*(a*c)=k e*z)
 (zz:z*z=k f)(za:z*a=a*z)(zc:z*c=c*z)(half:k sigma=mon_unit).
Local Definition rho_zero:k rho=mon_unit:=
 binary_defect_relation (grp_homo_compose k (@grp_prod_inl defect_group abgroup_Z))
   (fun v=>cen (v,0%int)) a c z a4 c3 ac2 zz za zc.
Local Notation s:=(((-3,(4,1)),1)%int:correction_group).
Local Notation t:=(((-3,(4,1)),0)%int:correction_group).
Local Notation r:=(((-12,(16,4)),4)%int:correction_group).
Local Notation aa:=(k s*a).
Local Notation cc:=(k t*c).
Local Notation center:=(k r*z).
Local Definition ma:weighted k s aa a:=idpath.
Local Definition mc:weighted k t cc c:=idpath.
Local Definition mz:weighted k r center z:=idpath.
Local Notation mul:=(weight_product k cen).
Local Definition adjusted_a4:(aa*aa)*(aa*aa)=center :=
 rewrite_under_weight k (mul (mul ma ma) (mul ma ma)) a4.
Local Definition adjusted_c3:(cc*cc)*cc=mon_unit :=
 rewrite_under_weight k (mul (mul mc mc) mc) c3 @ (grp_homo_op k _ _)^ @ rho_zero.
Local Definition adjusted_ac:(aa*cc)*(aa*cc)=center.
Proof.
 refine (rewrite_under_weight k (mul (mul ma mc) (mul ma mc)) ac2 @ grp_assoc _ _ _ @ _).
 apply (ap (fun b=>b*z)).
 refine ((grp_homo_op k _ _)^ @ _).
 exact (equal_coefficients k sigma _ r half idpath).
Defined.
Local Definition adjusted_zz:center*center=mon_unit.
Proof.
 refine (rewrite_under_weight k (mul mz mz) zz @ (grp_homo_op k _ _)^ @ _).
 change (k (((rho*rho)*rho)*inv ((sigma*sigma)*(sigma*sigma)))=mon_unit).
 rewrite grp_homo_op,grp_homo_inv,!grp_homo_op,rho_zero,half.
 rewrite !grp_unit_l,grp_inv_unit. reflexivity.
Defined.
Definition corrected_binary_hom : GroupHomomorphism BinaryOctahedral.BinaryOctahedral.group G :=
 TriangleRewriting.binary_triangle_hom aa cc center adjusted_a4 adjusted_c3 adjusted_ac adjusted_zz
  (commute_shifts k cen r s z a za idpath) (commute_shifts k cen r t z c zc idpath).
Definition corrected_turn : corrected_binary_hom BinaryOctahedral.BinaryOctahedral.a=aa:=grp_unit_r aa.
Definition corrected_cycle : corrected_binary_hom BinaryOctahedral.BinaryOctahedral.c=cc:=grp_unit_r cc.
End Correction.
