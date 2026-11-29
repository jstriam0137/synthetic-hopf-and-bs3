From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.WildCat Require Import Core.
Require ClassExtension SecondClassKernel.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module ClassExtensionMaps.
Module E:=ClassExtension.ClassExtension.
Module K:=SecondClassKernel.SecondClassKernel.
Section Post.
Context `{Univalence}(G:Group){Z T:Type}(hz:IsTrunc 2 Z)(ht:IsTrunc 2 T)
 (f:ClassifyingSpace G->Z)(u:Z->T).
Let b:=@bbase G.
Let P:=K.fiber f b.
Let Q:=K.fiber (u o f) b.
Local Definition post_map (x:sig P):sig Q:=(x.1;ap u x.2).
Definition post:GroupHomomorphism (E.total_group G Z hz f) (E.total_group G T ht (u o f)):=
 @Build_GroupHomomorphism (E.total_group G Z hz f) (E.total_group G T ht (u o f))
  (@ap _ _ post_map (K.basepoint f b) (K.basepoint f b)) (@ap_pp _ _ post_map _ _ _).
Definition post_projects (g:E.total_group G Z hz f):E.project G T ht (u o f) (post g)=E.project G Z hz f g.
Proof. apply (equiv_inj (@equiv_g_loops_bg _ G)).
 exact (E.projects G T ht (u o f) _ @ (ap_compose post_map pr1 g)^ @ (E.projects G Z hz f g)^).
Defined.
Definition post_vertical (v:E.coefficient_group G Z hz f):post (E.vertical G Z hz f v)=
 E.vertical G T ht (u o f) (ap (@ap _ _ u (f b) (f b)) v).
Proof. refine ((ap_compose (exist P b) post_map v)^ @ _).
 exact (ap_compose (@ap _ _ u (f b) (f b)) (exist Q b) v).
Defined.
End Post.
Section Pre.
Context `{Univalence}{G Hh:Group}(j:GroupHomomorphism G Hh){Z:Type}(hz:IsTrunc 2 Z)
 (f:ClassifyingSpace Hh->Z).
Let J:=fmap pClassifyingSpace j.
Let pull:=f o J.
Let P:=K.fiber pull (@bbase G).
Let Q:=K.fiber f (@bbase Hh).
Local Definition pre_map (x:sig P):sig Q:=(J x.1;x.2).
Definition pre:GroupHomomorphism (E.total_group G Z hz pull) (E.total_group Hh Z hz f):=
 @Build_GroupHomomorphism (E.total_group G Z hz pull) (E.total_group Hh Z hz f)
  (@ap _ _ pre_map (K.basepoint pull bbase) (K.basepoint pull bbase))
  (@ap_pp _ _ pre_map _ _ _).
Definition pre_vertical (v:E.coefficient_group G Z hz pull):pre (E.vertical G Z hz pull v)=E.vertical Hh Z hz f v:=
 (ap_compose (exist P bbase) pre_map v)^.
Definition pre_projects (g:E.total_group G Z hz pull):E.project Hh Z hz f (pre g)=j(E.project G Z hz pull g).
Proof. apply (equiv_inj (@equiv_g_loops_bg _ Hh)).
 refine (E.projects Hh Z hz f _ @ (ap_compose pre_map pr1 g)^ @ ap_compose pr1 J g @ _).
 refine (ap (ap J) (E.projects G Z hz pull g)^ @ _).
 exact (ClassifyingSpace_rec_beta_bloop _ _ _ _ _).
Defined.
End Pre.
End ClassExtensionMaps.
