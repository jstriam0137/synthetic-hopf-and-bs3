From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
Require SecondClassKernel SecondClassSections.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module ClassExtension.
Module K:=SecondClassKernel.SecondClassKernel.
Module S:=SecondClassSections.SecondClassSections.
Section Extension.
Context `{Univalence}(G:Group)(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace G -> Z).
Local Notation b:=(@bbase G).
Local Notation z:=(f b).
Local Notation fiber:=(K.fiber f b).
Local Notation base:=(K.basepoint f b).
Definition total_group:=@LoopGroup [sig fiber,base] (@S.total_groupoid G Z hz f).
Definition coefficient_group : AbGroup :=
 Build_AbGroup (@LoopGroup [z=z,idpath z] (@istrunc_paths Z 1 hz z z)) eckmann_hilton.
Definition vertical:GroupHomomorphism coefficient_group total_group:=
 @Build_GroupHomomorphism coefficient_group total_group (K.vertical f b) (K.vertical_concat f b).
Local Definition read:GroupHomomorphism total_group (LoopGroup (pClassifyingSpace G)):=
 @Build_GroupHomomorphism total_group (LoopGroup (pClassifyingSpace G))
   (@ap _ _ (@pr1 _ fiber) base base) (@ap_pp _ _ (@pr1 _ fiber) base base base).
Definition project:=grp_homo_compose (grp_iso_inverse (@grp_iso_g_loopgroup_bg _ G)) read.
Definition projects (u:total_group):bloop (project u)=ap pr1 u:=
 eisretr (@equiv_g_loops_bg _ G) (ap pr1 u).
Definition central (x:coefficient_group)(u:total_group): vertical x*u=u*vertical x:=
 (K.central f b x u)^.
Definition vertical_projects (x:coefficient_group):project(vertical x)=mon_unit.
Proof. apply (equiv_inj (@equiv_g_loops_bg _ G)).
 exact (projects _ @ ap (ap pr1) (K.vertical_formula f b x) @ (K.vertical_kernel f b x).2 @ bloop_id^).
Defined.
Definition kernel (u:total_group)(p:project u=mon_unit):{x:coefficient_group & vertical x=u}:=
 K.kernel_element f b u ((projects u)^ @ ap bloop p @ bloop_id).
Definition vertical_injective (x y:coefficient_group)(p:vertical x=vertical y):x=y.
Proof. apply (equiv_inj (K.vertical_kernel f b)),path_sigma_hprop.
 exact ((K.vertical_formula f b x)^ @ p @ K.vertical_formula f b y).
Defined.
Definition surjects (sc:IsConnected (Tr 1) Z)(g:G):merely(hfiber project g).
Proof. refine (Trunc_functor (-1) _ (K.lifts f b sc (bloop g))). intros [u p]. exists u.
 apply (equiv_inj (@equiv_g_loops_bg _ G)). exact (projects u @ p).
Defined.
Definition section_null (s:GroupHomomorphism G total_group)(right:forall g,project(s g)=g):
 forall x,z=f x.
Proof.
 apply (S.lifts_to_sections G Z hz f 1). exists s. split.
 - intro g. exact ((projects _)^ @ ap bloop (right g)).
 - exact (grp_homo_op s).
Defined.
End Extension.
End ClassExtension.
