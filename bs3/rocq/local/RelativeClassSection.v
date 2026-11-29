From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.WildCat Require Import Core.
Require Import ClassExtensionData.
Require ClassExtension.
Local Open Scope pointed_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.
Module RelativeClassSection.
Module E:=ClassExtension.ClassExtension.
Module B:=ClassExtensionData.ClassExtensionData.
Definition induced {G H:Group}(j:GroupHomomorphism G H):ClassifyingSpace G->ClassifyingSpace H :=
  fmap pClassifyingSpace j.
Definition nullity {G H:Group}{Z:Type}(j:GroupHomomorphism G H)(f:ClassifyingSpace H->Z):=
  forall z:ClassifyingSpace G,f (@bbase H)=f(induced j z).
Definition zero {G:Group}{Z:Type}(f:ClassifyingSpace G->Z):=
  forall z:ClassifyingSpace G,f (@bbase G)=f z.
Definition surjects `{Univalence}(G:Group)(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace G->Z)
  (sc:IsConnected (Tr 1) Z):forall g,merely(hfiber (proj (B.bundle G Z hz f)) g):=
  E.surjects G Z hz f sc.
Definition faithful `{Univalence}(G:Group)(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace G->Z):
  forall a b:coeff(B.bundle G Z hz f),vert(B.bundle G Z hz f) a=vert(B.bundle G Z hz f) b->a=b :=
  E.vertical_injective G Z hz f.
Section Lift.
Context `{Univalence}{G Hh:Group}(j:GroupHomomorphism G Hh){Z:Type}
  (hz:IsTrunc 2 Z)(f:ClassifyingSpace Hh->Z).
Let J:=induced j.
Let F:=E.K.fiber f (@bbase Hh).
Let b:=E.K.basepoint f (@bbase Hh).
Variable null:nullity j f.
Local Definition section_map (x:ClassifyingSpace G):sig F := (J x;(null bbase)^ @ null x).
Local Definition at_base:section_map bbase=b :=
  path_sigma' F 1 (concat_Vp (null bbase)).
Local Definition pointed_map:pClassifyingSpace G->*[sig F,b] := Build_pMap section_map at_base.
Local Definition total1:IsTrunc 1 (sig F):=E.S.total_groupoid Hh Z hz f.
Definition lift:GroupHomomorphism G (total(B.bundle Hh Z hz f)):=
  grp_homo_compose (@grp_homo_loops _ (pClassifyingSpace G) [sig F,b] _ total1 pointed_map)
    (@grp_iso_g_loopgroup_bg _ G).
Local Definition base_projects:ap pr1 at_base=1 := ap_pr1_path_sigma _ _.
Definition projects (v:G):proj (B.bundle Hh Z hz f) (lift v)=j v.
Proof.
  apply (equiv_inj (@equiv_g_loops_bg _ Hh)). refine (E.projects Hh Z hz f _ @ _).
  change (ap pr1 (at_base^ @ (ap section_map (bloop v) @ at_base))=bloop(j v)).
  rewrite !ap_pp,ap_V,base_projects,concat_1p,concat_p1. refine ((ap_compose section_map pr1 (bloop v))^ @ _).
  exact (ClassifyingSpace_rec_beta_bloop _ _ _ _ _).
Defined.
End Lift.
Section Absolute.
Context `{Univalence}(G:Group)(Z:Type)(hz:IsTrunc 2 Z)(f:ClassifyingSpace G->Z)(n:zero f).
Let j:=@grp_homo_id G.
Local Definition hom:GroupHomomorphism G (total (B.bundle G Z hz f)):=
  lift j hz f (fun x=>n (induced j x)).
Definition split:{h:GroupHomomorphism G (total(B.bundle G Z hz f)) &
  forall g,proj (B.bundle G Z hz f) (h g)=g}.
Proof. exists hom. exact (projects j hz f (fun x=>n (induced j x))). Defined.
End Absolute.
End RelativeClassSection.
