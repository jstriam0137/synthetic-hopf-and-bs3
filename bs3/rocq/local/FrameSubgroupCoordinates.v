Require BinaryOctahedral OctahedralAction.
From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import CoverSubgroupCoordinates MarkedMonodromy CoverLoopFunctor
 CoverStabilizer WindingPushout TorsorFundamentalGroup.
Require Import MarkedMonodromyWithSet.
Require MarkedStabilizerTable SubgroupDiagramData.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module FrameSubgroupCoordinates.
Module T:=MarkedStabilizerTable.MarkedStabilizerTable.
Module R:=T.R.
Module M:=T.M.
Section Subgroups.
Context `{Univalence}(Y:R.base->Type)(t:Y R.origin).
Let X:=sig Y.
Let w:X:=(R.origin;t).
Let ax:=fun x:X=>R.axes x.1.
Let dg:=fun x:X=>M.diagonals x.1.
Let axset:=fun x:X=>M.axes_set x.1.
Let dgset:=fun x:X=>M.diagonals_set x.1.
Local Existing Instances axset dgset.
Let both:=fun w:X=>(ax w*dg w)%type.
Let i:ax w:=R.axes_at_origin^-1 OctahedralAction.OctahedralAction.z_axis.
Let d:dg w:=M.diagonals_at_origin^-1 M.main_diagonal.
Let b:sig both:=(w;(i,d)).
Let G:=Pi1 [X,w].
Let q:=grp_homo_compose (torsor_pi_read R.rotation_group) (WindingPushout.group_action_on_paths (@pr1 R.base Y) w).
Context (e:GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group G)(over:forall h,q(e h)=R.quotient h).
Local Definition axis_fixed (h:BinaryOctahedral.BinaryOctahedral.form):
 (monodromy ax axset w i (e h)=i) <~> (R.act_axis (R.inverse(R.quotient h)) OctahedralAction.OctahedralAction.z_axis=OctahedralAction.OctahedralAction.z_axis).
Proof.
 refine (equiv_concat_l (ap (fun g=>R.act_axis (R.inverse g) OctahedralAction.OctahedralAction.z_axis) (over h))^ _ oE _).
 exact (@mark_at _ R.rotation_group OctahedralAction.OctahedralAction.axis _ R.act_axis Y t axset i OctahedralAction.OctahedralAction.z_axis
  (eisretr R.axes_at_origin _) (equiv_isequiv R.axes_at_origin) (e h)).
Defined.
Local Opaque M.act R.inverse R.quotient R.lift BinaryOctahedral.BinaryOctahedral.multiply.
Let rotated (h:BinaryOctahedral.BinaryOctahedral.form):M.diagonal:=M.act (R.inverse(R.quotient h)) M.main_diagonal.
Let moved (h:BinaryOctahedral.BinaryOctahedral.form):dg w:=monodromy dg dgset w d (e h).
Local Definition diag_fixed (h:BinaryOctahedral.BinaryOctahedral.form):(moved h=d) <~> (rotated h=M.main_diagonal).
Proof.
 refine (equiv_concat_l (ap (fun g=>M.act (R.inverse g) M.main_diagonal) (over h))^ _ oE _).
 exact (@mark_at _ R.rotation_group M.diagonal _ M.act Y t dgset d M.main_diagonal
  (eisretr M.diagonals_at_origin _) (equiv_isequiv M.diagonals_at_origin) (e h)).
Defined.
Definition axis_iso:=cover_subgroup_iso ax axset w i e BinaryOctahedral.BinaryOctahedral.q16
 (fun h p=>T.axis_mem h (axis_fixed h p)) (fun h p=>(axis_fixed h)^-1 (T.axis_fix h p)).
Definition diagonal_iso:=cover_subgroup_iso dg dgset w d e BinaryOctahedral.BinaryOctahedral.dic3
 (fun h p=>T.diag_mem h (diag_fixed h p)) (fun h p=>(diag_fixed h)^-1 (T.diag_fix h p)).
Let pair_read:=mark_pair ax dg axset dgset w i d.
Definition flag_iso:=cover_subgroup_iso both (fun _=>_) w (i,d) e BinaryOctahedral.BinaryOctahedral.common
 (fun h p=>(T.axis_mem h (axis_fixed h (ap fst ((pair_read (e h))^ @ p))),
            T.diag_mem h (diag_fixed h (ap snd ((pair_read (e h))^ @ p)))))
 (fun h p=>pair_read (e h) @ path_prod' ((axis_fixed h)^-1 (T.axis_fix h (fst p)))
   ((diag_fixed h)^-1 (T.diag_fix h (snd p)))).
Definition axis_square (g:Pi1[sig both,b]):
 axis_iso (WindingPushout.group_action_on_paths (M.flag_axis Y) b g)=BinaryOctahedral.BinaryOctahedral.common_q16(flag_iso g).
Proof. apply path_sigma_hprop. exact (ap (grp_iso_inverse e) (pi_compose_on_classes (M.flag_axis Y) pr1 b g)). Defined.
Definition diagonal_square (g:Pi1[sig both,b]):
 diagonal_iso (WindingPushout.group_action_on_paths (M.flag_diagonal Y) b g)=BinaryOctahedral.BinaryOctahedral.common_dic3(flag_iso g).
Proof. apply path_sigma_hprop. exact (ap (grp_iso_inverse e) (pi_compose_on_classes (M.flag_diagonal Y) pr1 b g)). Defined.
Definition axis_projects (g:Pi1 [sig ax,(w;i)]):
 (axis_iso g).1=(grp_iso_inverse e)(inclusion ax w i g):=idpath.
Definition diagonal_projects (g:Pi1 [sig dg,(w;d)]):
 (diagonal_iso g).1=(grp_iso_inverse e)(inclusion dg w d g):=idpath.
Definition diagram:=@SubgroupDiagramData.SubgroupDiagramData.Build_diagram X ax dg w i d (grp_iso_inverse e)
  flag_iso axis_iso diagonal_iso axis_square diagonal_square axis_projects diagonal_projects.
End Subgroups.
End FrameSubgroupCoordinates.
