From HoTT Require Import Basics Types.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
Require Import PointwiseAbelianMaps.
From HoTT.Spaces Require Import Int.
Require Import OctahedralObstruction.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** Evaluation of the four integer coordinates used to adjust a lift of the
    binary triangle presentation. *)
Definition eval_pair {P Q:Group}{A:AbGroup}
 (p:GroupHomomorphism P A)(q:GroupHomomorphism Q A):GroupHomomorphism (grp_prod P Q) A :=
 pointwise_product (grp_homo_compose p grp_prod_pr1) (grp_homo_compose q grp_prod_pr2).
Section Evaluate.
Context {A:AbGroup}(d e f v:A).
Definition correction_eval:GroupHomomorphism correction_group A:=
 eval_pair (eval_pair (grp_pow_homo d) (eval_pair (grp_pow_homo e) (grp_pow_homo f))) (grp_pow_homo v).
Local Ltac simplify_basis :=
 cbn; repeat first [rewrite grp_unit_l|rewrite grp_unit_r]; reflexivity.
Definition first_defect:correction_eval (((1,(0,0)),0)%int)=d.
Proof. simplify_basis. Defined.
Definition second_defect:correction_eval (((0,(1,0)),0)%int)=e.
Proof. simplify_basis. Defined.
Definition third_defect:correction_eval (((0,(0,1)),0)%int)=f.
Proof. simplify_basis. Defined.
Definition correction_half (h:v*v=e):correction_eval (((0,(1,0)),-2)%int)=mon_unit.
Proof.
 change ((mon_unit*((e*mon_unit)*mon_unit))*(inv v*(inv v*mon_unit))=mon_unit).
 rewrite !grp_unit_r,!grp_unit_l,<-h. refine (_ @ grp_inv_r (v*v)).
 exact (ap (fun x=>(v*v)*x) (grp_inv_op v v)^).
Defined.
End Evaluate.
