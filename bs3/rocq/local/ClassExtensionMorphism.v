From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.WildCat Require Import Core.
Require Import ClassExtensionData ExtensionLifting.
Require ClassExtensionMaps.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Record extension_map {G Q:Group}(x:extension_data G)(y:extension_data Q)(j:GroupHomomorphism G Q):={
  map_lift:GroupHomomorphism (total x) (total y);
  map_coeff:GroupHomomorphism (coeff x) (coeff y);
  map_proj:forall s,proj y(map_lift s)=j(proj x s);
  map_vert:forall a,map_lift(vert x a)=vert y(map_coeff a)
}.
Arguments map_lift {_ _ _ _ _} _.
Arguments map_coeff {_ _ _ _ _} _.
Arguments map_proj {_ _ _ _ _} _.
Arguments map_vert {_ _ _ _ _} _.
Definition prescribe_lift {G Q:Group}{x:extension_data G}{y:extension_data Q}{j:GroupHomomorphism G Q}
 (m:extension_map x y j)(onto:forall g,merely(hfiber (proj x) g))
 (coeff_onto:forall v,merely(hfiber (map_coeff m) v)):=
 @compatible_extension_lift (total x) (total y) G Q (coeff x)(coeff y) (proj x) (proj y)
 (map_lift m) j (map_proj m) (vert x)(vert y)(map_coeff m) (map_vert m) (over_unit x) onto (fiber_at_unit y) coeff_onto.
Module ClassExtensionMorphism.
Module E:=ClassExtensionData.ClassExtensionData.
Module M:=ClassExtensionMaps.ClassExtensionMaps.
Section Pre.
Context `{Univalence}{G Q:Group}(j:GroupHomomorphism G Q){Z:Type}(hz:IsTrunc 2 Z)
 (f:ClassifyingSpace Q->Z).
Let J:=fmap pClassifyingSpace j.
Let pull:=f o J.
Let x:=E.bundle G Z hz pull.
Let y:=E.bundle Q Z hz f.
Let P:=M.K.fiber pull (@bbase G).
Let D:=M.K.fiber f (@bbase Q).
Let raw: sig P->sig D:=fun u=>(J u.1;u.2).
Local Definition lift_pre:GroupHomomorphism (total x) (total y):=
 @Build_GroupHomomorphism (total x) (total y)
 (@ap _ _ raw (M.K.basepoint pull bbase) (M.K.basepoint pull bbase)) (@ap_pp _ _ raw _ _ _).
Local Definition coeff_pre:GroupHomomorphism (coeff x)(coeff y):=
 @Build_GroupHomomorphism (coeff x)(coeff y) (fun t=>t) (fun _ _=>idpath).
Local Definition pre_proj (s:total x):proj y(lift_pre s)=j(proj x s).
Proof.
 apply (equiv_inj (@equiv_g_loops_bg _ Q)).
 refine (E.E.projects Q Z hz f _ @ (ap_compose raw pr1 s)^ @ ap_compose pr1 J s @ _).
 refine (ap (ap J) (E.E.projects G Z hz pull s)^ @ _).
 exact (ClassifyingSpace_rec_beta_bloop _ _ _ _ _).
Defined.
Local Definition pre_vert (a:coeff x):lift_pre(vert x a)=vert y(coeff_pre a):=
 (ap_compose (exist P bbase) raw a)^.
Definition restriction:extension_map x y j:=@Build_extension_map G Q x y j lift_pre coeff_pre pre_proj pre_vert.
Definition coefficient_onto (u:coeff y):merely(hfiber (map_coeff restriction) u):=tr(u;idpath).
Definition restriction_lifts (sc:IsConnected (Tr 1) Z):=
 @prescribe_lift G Q x y j restriction (E.E.surjects G Z hz pull sc) coefficient_onto.
End Pre.
Section Post.
Context `{Univalence}(G:Group){Z T:Type}(hz:IsTrunc 2 Z)(ht:IsTrunc 2 T)
 (f:ClassifyingSpace G->Z)(u:Z->T).
Let x:=E.bundle G Z hz f.
Let y:=E.bundle G T ht (u o f).
Let b:=@bbase G.
Definition induced_on_coeff:GroupHomomorphism (coeff x)(coeff y):=
 @Build_GroupHomomorphism (coeff x)(coeff y) (ap (@ap _ _ u (f b)(f b)))
 (@ap_pp _ _ (@ap _ _ u (f b)(f b)) _ _ _).
Definition postcomposition:extension_map x y (@grp_homo_id G):=
 @Build_extension_map G G x y (@grp_homo_id G) (M.post G hz ht f u) induced_on_coeff
  (M.post_projects G hz ht f u) (M.post_vertical G hz ht f u).
End Post.
End ClassExtensionMorphism.
