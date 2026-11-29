From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Pushout Coeq.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells FlagDisk SignedFlags FlagSubcomplex.
Local Open Scope path_scope.
(** Closed stars and antistars for the three ranks of the octahedral flag
    presentation. Each contraction uses a spanning tree in the disc graph
    and the complementary dual tree rooted in the exterior. *)
Module CornerPlus.
Inductive V := v01 | e110 | e111 | e210 | e211 | f100 | f110 | f101 | f111.
Inductive E := a1100 | a1110 | a2100 | a2110 | c1000 | b1001 | b1002 | c1100 | b1101 | b1102 | c1010 | b1011 | b1012 | c1110 | b1111 | b1112.
Inductive F := t10010 | t10020 | t11010 | t11020 | t10110 | t10120 | t11110 | t11120.
Local Definition src (x:E):V := match x with
 | a1100=>v01
 | a1110=>v01
 | a2100=>v01
 | a2110=>v01
 | c1000=>v01
 | b1001=>e110
 | b1002=>e210
 | c1100=>v01
 | b1101=>e110
 | b1102=>e211
 | c1010=>v01
 | b1011=>e111
 | b1012=>e210
 | c1110=>v01
 | b1111=>e111
 | b1112=>e211
 end.
Local Definition tgt (x:E):V := match x with
 | a1100=>e110
 | a1110=>e111
 | a2100=>e210
 | a2110=>e211
 | c1000=>f100
 | b1001=>f100
 | b1002=>f100
 | c1100=>f110
 | b1101=>f110
 | b1102=>f110
 | c1010=>f101
 | b1011=>f101
 | b1012=>f101
 | c1110=>f111
 | b1111=>f111
 | b1112=>f111
 end.
Local Definition first (x:F):E := match x with
 | t10010=>a1100
 | t10020=>a2100
 | t11010=>a1100
 | t11020=>a2110
 | t10110=>a1110
 | t10120=>a2100
 | t11110=>a1110
 | t11120=>a2110
 end.
Local Definition last (x:F):E := match x with
 | t10010=>b1001
 | t10020=>b1002
 | t11010=>b1101
 | t11020=>b1102
 | t10110=>b1011
 | t10120=>b1012
 | t11110=>b1111
 | t11120=>b1112
 end.
Local Definition long (x:F):E := match x with
 | t10010=>c1000
 | t10020=>c1000
 | t11010=>c1100
 | t11020=>c1100
 | t10110=>c1010
 | t10120=>c1010
 | t11110=>c1110
 | t11120=>c1110
 end.
Local Definition cap:FlagPresentation.
Proof. refine (Build_FlagPresentation V E src tgt F first last long _ _ _); intros []; reflexivity. Defined.
Local Definition functionsV `{Funext} (P:V->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xv01:P v01) (xe110:P e110) (xe111:P e111) (xe210:P e210) (xe211:P e211) (xf100:P f100) (xf110:P f110) (xf101:P f101) (xf111:P f111), Q (fun i => match i as j return P j with
 | v01=>xv01
 | e110=>xe110
 | e111=>xe111
 | e210=>xe210
 | e211=>xe211
 | f100=>xf100
 | f110=>xf110
 | f101=>xf101
 | f111=>xf111
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f v01) (f e110) (f e111) (f e210) (f e211) (f f100) (f f110) (f f101) (f f111))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsE `{Funext} (P:E->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xa1100:P a1100) (xa1110:P a1110) (xa2100:P a2100) (xa2110:P a2110) (xc1000:P c1000) (xb1001:P b1001) (xb1002:P b1002) (xc1100:P c1100) (xb1101:P b1101) (xb1102:P b1102) (xc1010:P c1010) (xb1011:P b1011) (xb1012:P b1012) (xc1110:P c1110) (xb1111:P b1111) (xb1112:P b1112), Q (fun i => match i as j return P j with
 | a1100=>xa1100
 | a1110=>xa1110
 | a2100=>xa2100
 | a2110=>xa2110
 | c1000=>xc1000
 | b1001=>xb1001
 | b1002=>xb1002
 | c1100=>xc1100
 | b1101=>xb1101
 | b1102=>xb1102
 | c1010=>xc1010
 | b1011=>xb1011
 | b1012=>xb1012
 | c1110=>xc1110
 | b1111=>xb1111
 | b1112=>xb1112
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f a1100) (f a1110) (f a2100) (f a2110) (f c1000) (f b1001) (f b1002) (f c1100) (f b1101) (f b1102) (f c1010) (f b1011) (f b1012) (f c1110) (f b1111) (f b1112))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsF `{Funext} (P:F->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xt10010:P t10010) (xt10020:P t10020) (xt11010:P t11010) (xt11020:P t11020) (xt10110:P t10110) (xt10120:P t10120) (xt11110:P t11110) (xt11120:P t11120), Q (fun i => match i as j return P j with
 | t10010=>xt10010
 | t10020=>xt10020
 | t11010=>xt11010
 | t11020=>xt11020
 | t10110=>xt10110
 | t10120=>xt10120
 | t11110=>xt11110
 | t11120=>xt11120
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f t10010) (f t10020) (f t11010) (f t11020) (f t10110) (f t10120) (f t11110) (f t11120))). apply path_forall. intros []; reflexivity. Defined.
Local Definition point_labels {Y:Type}(y:Y): flag_cells cap Y.
Proof. exists (fun i=>match i return Y with | v01=>y | e110=>y | e111=>y | e210=>y | e211=>y | f100=>y | f110=>y | f101=>y | f111=>y end). unshelve eexists; intros []; reflexivity. Defined.
Local Definition labels_contract `{Funext} (Y:Type)(c:flag_cells cap Y):c=point_labels (c.1 v01).
Proof. destruct c as [v [e t]]. revert t. revert e. revert v.
 snapply functionsV. intros xv01 xe110 xe111 xe210 xe211 xf100 xf110 xf101 xf111.
 snapply functionsE. intros pa1100 pa1110 pa2100 pa2110 pc1000 pb1001 pb1002 pc1100 pb1101 pb1102 pc1010 pb1011 pb1012 pc1110 pb1111 pb1112.
 snapply functionsF. intros qt10010 qt10020 qt11010 qt11020 qt10110 qt10120 qt11110 qt11120.
 change (xv01=xe110) in pa1100.
 change (xv01=xe111) in pa1110.
 change (xv01=xe210) in pa2100.
 change (xv01=xe211) in pa2110.
 change (xv01=xf100) in pc1000.
 change (xe110=xf100) in pb1001.
 change (xe210=xf100) in pb1002.
 change (xv01=xf110) in pc1100.
 change (xe110=xf110) in pb1101.
 change (xe211=xf110) in pb1102.
 change (xv01=xf101) in pc1010.
 change (xe111=xf101) in pb1011.
 change (xe210=xf101) in pb1012.
 change (xv01=xf111) in pc1110.
 change (xe111=xf111) in pb1111.
 change (xe211=xf111) in pb1112.
 change (FlagCells.triangle_relation pa1100 pb1001 pc1000) in qt10010.
 change (FlagCells.triangle_relation pa2100 pb1002 pc1000) in qt10020.
 change (FlagCells.triangle_relation pa1100 pb1101 pc1100) in qt11010.
 change (FlagCells.triangle_relation pa2110 pb1102 pc1100) in qt11020.
 change (FlagCells.triangle_relation pa1110 pb1011 pc1010) in qt10110.
 change (FlagCells.triangle_relation pa2100 pb1012 pc1010) in qt10120.
 change (FlagCells.triangle_relation pa1110 pb1111 pc1110) in qt11110.
 change (FlagCells.triangle_relation pa2110 pb1112 pc1110) in qt11120.
 destruct pa1100.
 destruct pa1110.
 destruct pa2100.
 destruct pa2110.
 destruct pc1000.
 destruct pc1100.
 destruct pc1010.
 destruct pc1110.
 move qt10010 before pb1001. revert dependent pb1001. snapply (erase_triangle_edge (inl false)).
 move qt10020 before pb1002. revert dependent pb1002. snapply (erase_triangle_edge (inl false)).
 move qt11010 before pb1101. revert dependent pb1101. snapply (erase_triangle_edge (inl false)).
 move qt11020 before pb1102. revert dependent pb1102. snapply (erase_triangle_edge (inl false)).
 move qt10110 before pb1011. revert dependent pb1011. snapply (erase_triangle_edge (inl false)).
 move qt10120 before pb1012. revert dependent pb1012. snapply (erase_triangle_edge (inl false)).
 move qt11110 before pb1111. revert dependent pb1111. snapply (erase_triangle_edge (inl false)).
 move qt11120 before pb1112. revert dependent pb1112. snapply (erase_triangle_edge (inl false)).
 reflexivity. Qed.
Local Definition cap_contract `{Funext}:Contr (flag_realization cap).
Proof. pose (root:=@pushl _ _ _ (FlagCells.boundary_loop cap) (@fst F Circle) (coeq v01)). refine (Build_Contr _ root _). assert (p:const root=idmap). { apply (equiv_inj (flag_cells_equiv cap _)). exact (labels_contract _ (flag_cells_equiv cap _ (const root)) @ (labels_contract _ (flag_cells_equiv cap _ idmap))^). } exact (ap10 p). Qed.
Definition closed_vertex (v:UnitVertex):Bool := match v with
 | V_v00=>false
 | V_v01=>true
 | V_v10=>false
 | V_v11=>false
 | V_v20=>false
 | V_v21=>false
 | V_e000=>false
 | V_e001=>false
 | V_e010=>false
 | V_e011=>false
 | V_e100=>false
 | V_e101=>false
 | V_e110=>true
 | V_e111=>true
 | V_e200=>false
 | V_e201=>false
 | V_e210=>true
 | V_e211=>true
 | V_f000=>false
 | V_f100=>true
 | V_f010=>false
 | V_f110=>true
 | V_f001=>false
 | V_f101=>true
 | V_f011=>false
 | V_f111=>true
 end.
Local Definition P:=flag_subcomplex full_presentation closed_vertex.
Local Definition includeV (x:V):flag_vertex P.
Proof. destruct x.
 - exists (V_v01). reflexivity.
 - exists (V_e110). reflexivity.
 - exists (V_e111). reflexivity.
 - exists (V_e210). reflexivity.
 - exists (V_e211). reflexivity.
 - exists (V_f100). reflexivity.
 - exists (V_f110). reflexivity.
 - exists (V_f101). reflexivity.
 - exists (V_f111). reflexivity.
Defined.
Local Definition selectV (x:flag_vertex P):V.
Proof. destruct x as [x p]. destruct x.
 - first [discriminate p].
 - exact v01.
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - exact e110.
 - exact e111.
 - first [discriminate p].
 - first [discriminate p].
 - exact e210.
 - exact e211.
 - first [discriminate p].
 - exact f100.
 - first [discriminate p].
 - exact f110.
 - first [discriminate p].
 - exact f101.
 - first [discriminate p].
 - exact f111.
Defined.
Local Definition enumV : V<~>flag_vertex P.
Proof. refine (equiv_adjointify includeV selectV _ _).
 - intros [x p]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p ].
 - intros []; reflexivity. Defined.
Local Definition includeE (x:E):flag_edge P.
Proof. destruct x.
 - exists (E_a1100). split; reflexivity.
 - exists (E_a1110). split; reflexivity.
 - exists (E_a2100). split; reflexivity.
 - exists (E_a2110). split; reflexivity.
 - exists (E_c1000). split; reflexivity.
 - exists (E_b1001). split; reflexivity.
 - exists (E_b1002). split; reflexivity.
 - exists (E_c1100). split; reflexivity.
 - exists (E_b1101). split; reflexivity.
 - exists (E_b1102). split; reflexivity.
 - exists (E_c1010). split; reflexivity.
 - exists (E_b1011). split; reflexivity.
 - exists (E_b1012). split; reflexivity.
 - exists (E_c1110). split; reflexivity.
 - exists (E_b1111). split; reflexivity.
 - exists (E_b1112). split; reflexivity.
Defined.
Local Definition selectE (x:flag_edge P):E.
Proof. destruct x as [x [p q]]. destruct x.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact a1100.
 - first [discriminate p|discriminate q].
 - exact a1110.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact a2100.
 - first [discriminate p|discriminate q].
 - exact a2110.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact c1000.
 - exact b1001.
 - first [discriminate p|discriminate q].
 - exact b1002.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact c1100.
 - exact b1101.
 - first [discriminate p|discriminate q].
 - exact b1102.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact c1010.
 - exact b1011.
 - first [discriminate p|discriminate q].
 - exact b1012.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact c1110.
 - exact b1111.
 - first [discriminate p|discriminate q].
 - exact b1112.
 - first [discriminate p|discriminate q].
Defined.
Local Definition enumE : E<~>flag_edge P.
Proof. refine (equiv_adjointify includeE selectE _ _).
 - intros [x [p q]]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q ].
 - intros []; reflexivity. Defined.
Local Definition includeF (x:F):flag_triangle P.
Proof. destruct x.
 - exists (inl F_t10010). repeat split; reflexivity.
 - exists (inl F_t10020). repeat split; reflexivity.
 - exists (inl F_t11010). repeat split; reflexivity.
 - exists (inl F_t11020). repeat split; reflexivity.
 - exists (inl F_t10110). repeat split; reflexivity.
 - exists (inl F_t10120). repeat split; reflexivity.
 - exists (inl F_t11110). repeat split; reflexivity.
 - exists (inl F_t11120). repeat split; reflexivity.
Defined.
Local Definition selectF (x:flag_triangle P):F.
Proof. destruct x as [x [p [q u]]]. destruct x as [[]|[]].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t10010.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t10020.
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11010.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11020.
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t10110.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t10120.
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11110.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11120.
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
Defined.
Local Definition enumF : F<~>flag_triangle P.
Proof. refine (equiv_adjointify includeF selectF _ _).
 - intros [x [p [q u]]]. destruct x as [[]|[]]; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q | discriminate u].
 - intros []; reflexivity. Defined.
Local Definition cells_chart `{Univalence}:cap=P.
Proof. refine (SignedFlags.presentation_path cap P enumV enumE enumF _ _ _ _ _ _).1. all:try (intros [];apply path_sigma_hprop;reflexivity). apply hset_decpaths. intros x y. destruct x,y; first [left;reflexivity|right;discriminate]. Defined.
Definition closed_cap_contract `{Univalence}:Contr (flag_realization (flag_subcomplex full_presentation closed_vertex)) := transport (fun T=>Contr (flag_realization T)) cells_chart cap_contract.
End CornerPlus.

Module CornerMinus.
Inductive V := v00 | v10 | v11 | v20 | v21 | e000 | e001 | e010 | e011 | e100 | e101 | e110 | e111 | e200 | e201 | e210 | e211 | f000 | f100 | f010 | f110 | f001 | f101 | f011 | f111.
Inductive E := a0001 | a0002 | a0011 | a0012 | a0101 | a0102 | a0111 | a0112 | a1000 | a1002 | a1010 | a1012 | a1102 | a1112 | a2000 | a2001 | a2010 | a2011 | a2101 | a2111 | b0000 | c0000 | b0001 | c0001 | b0002 | c0002 | b1000 | b1001 | c1001 | b1002 | c1002 | b0100 | c0100 | b0101 | c0101 | b0102 | c0102 | b1100 | b1101 | c1101 | b1102 | c1102 | b0010 | c0010 | b0011 | c0011 | b0012 | c0012 | b1010 | b1011 | c1011 | b1012 | c1012 | b0110 | c0110 | b0111 | c0111 | b0112 | c0112 | b1110 | b1111 | c1111 | b1112 | c1112.
Inductive F := t00001 | t00002 | t00010 | t00012 | t00020 | t00021 | t10001 | t10002 | t10012 | t10021 | t01001 | t01002 | t01010 | t01012 | t01020 | t01021 | t11001 | t11002 | t11012 | t11021 | t00101 | t00102 | t00110 | t00112 | t00120 | t00121 | t10101 | t10102 | t10112 | t10121 | t01101 | t01102 | t01110 | t01112 | t01120 | t01121 | t11101 | t11102 | t11112 | t11121.
Local Definition src (x:E):V := match x with
 | a0001=>v10
 | a0002=>v20
 | a0011=>v10
 | a0012=>v21
 | a0101=>v11
 | a0102=>v20
 | a0111=>v11
 | a0112=>v21
 | a1000=>v00
 | a1002=>v20
 | a1010=>v00
 | a1012=>v21
 | a1102=>v20
 | a1112=>v21
 | a2000=>v00
 | a2001=>v10
 | a2010=>v00
 | a2011=>v11
 | a2101=>v10
 | a2111=>v11
 | b0000=>e000
 | c0000=>v00
 | b0001=>e100
 | c0001=>v10
 | b0002=>e200
 | c0002=>v20
 | b1000=>e000
 | b1001=>e110
 | c1001=>v10
 | b1002=>e210
 | c1002=>v20
 | b0100=>e010
 | c0100=>v00
 | b0101=>e100
 | c0101=>v11
 | b0102=>e201
 | c0102=>v20
 | b1100=>e010
 | b1101=>e110
 | c1101=>v11
 | b1102=>e211
 | c1102=>v20
 | b0010=>e001
 | c0010=>v00
 | b0011=>e101
 | c0011=>v10
 | b0012=>e200
 | c0012=>v21
 | b1010=>e001
 | b1011=>e111
 | c1011=>v10
 | b1012=>e210
 | c1012=>v21
 | b0110=>e011
 | c0110=>v00
 | b0111=>e101
 | c0111=>v11
 | b0112=>e201
 | c0112=>v21
 | b1110=>e011
 | b1111=>e111
 | c1111=>v11
 | b1112=>e211
 | c1112=>v21
 end.
Local Definition tgt (x:E):V := match x with
 | a0001=>e000
 | a0002=>e000
 | a0011=>e001
 | a0012=>e001
 | a0101=>e010
 | a0102=>e010
 | a0111=>e011
 | a0112=>e011
 | a1000=>e100
 | a1002=>e100
 | a1010=>e101
 | a1012=>e101
 | a1102=>e110
 | a1112=>e111
 | a2000=>e200
 | a2001=>e200
 | a2010=>e201
 | a2011=>e201
 | a2101=>e210
 | a2111=>e211
 | b0000=>f000
 | c0000=>f000
 | b0001=>f000
 | c0001=>f000
 | b0002=>f000
 | c0002=>f000
 | b1000=>f100
 | b1001=>f100
 | c1001=>f100
 | b1002=>f100
 | c1002=>f100
 | b0100=>f010
 | c0100=>f010
 | b0101=>f010
 | c0101=>f010
 | b0102=>f010
 | c0102=>f010
 | b1100=>f110
 | b1101=>f110
 | c1101=>f110
 | b1102=>f110
 | c1102=>f110
 | b0010=>f001
 | c0010=>f001
 | b0011=>f001
 | c0011=>f001
 | b0012=>f001
 | c0012=>f001
 | b1010=>f101
 | b1011=>f101
 | c1011=>f101
 | b1012=>f101
 | c1012=>f101
 | b0110=>f011
 | c0110=>f011
 | b0111=>f011
 | c0111=>f011
 | b0112=>f011
 | c0112=>f011
 | b1110=>f111
 | b1111=>f111
 | c1111=>f111
 | b1112=>f111
 | c1112=>f111
 end.
Local Definition first (x:F):E := match x with
 | t00001=>a0001
 | t00002=>a0002
 | t00010=>a1000
 | t00012=>a1002
 | t00020=>a2000
 | t00021=>a2001
 | t10001=>a0001
 | t10002=>a0002
 | t10012=>a1102
 | t10021=>a2101
 | t01001=>a0101
 | t01002=>a0102
 | t01010=>a1000
 | t01012=>a1002
 | t01020=>a2010
 | t01021=>a2011
 | t11001=>a0101
 | t11002=>a0102
 | t11012=>a1102
 | t11021=>a2111
 | t00101=>a0011
 | t00102=>a0012
 | t00110=>a1010
 | t00112=>a1012
 | t00120=>a2000
 | t00121=>a2001
 | t10101=>a0011
 | t10102=>a0012
 | t10112=>a1112
 | t10121=>a2101
 | t01101=>a0111
 | t01102=>a0112
 | t01110=>a1010
 | t01112=>a1012
 | t01120=>a2010
 | t01121=>a2011
 | t11101=>a0111
 | t11102=>a0112
 | t11112=>a1112
 | t11121=>a2111
 end.
Local Definition last (x:F):E := match x with
 | t00001=>b0000
 | t00002=>b0000
 | t00010=>b0001
 | t00012=>b0001
 | t00020=>b0002
 | t00021=>b0002
 | t10001=>b1000
 | t10002=>b1000
 | t10012=>b1001
 | t10021=>b1002
 | t01001=>b0100
 | t01002=>b0100
 | t01010=>b0101
 | t01012=>b0101
 | t01020=>b0102
 | t01021=>b0102
 | t11001=>b1100
 | t11002=>b1100
 | t11012=>b1101
 | t11021=>b1102
 | t00101=>b0010
 | t00102=>b0010
 | t00110=>b0011
 | t00112=>b0011
 | t00120=>b0012
 | t00121=>b0012
 | t10101=>b1010
 | t10102=>b1010
 | t10112=>b1011
 | t10121=>b1012
 | t01101=>b0110
 | t01102=>b0110
 | t01110=>b0111
 | t01112=>b0111
 | t01120=>b0112
 | t01121=>b0112
 | t11101=>b1110
 | t11102=>b1110
 | t11112=>b1111
 | t11121=>b1112
 end.
Local Definition long (x:F):E := match x with
 | t00001=>c0001
 | t00002=>c0002
 | t00010=>c0000
 | t00012=>c0002
 | t00020=>c0000
 | t00021=>c0001
 | t10001=>c1001
 | t10002=>c1002
 | t10012=>c1002
 | t10021=>c1001
 | t01001=>c0101
 | t01002=>c0102
 | t01010=>c0100
 | t01012=>c0102
 | t01020=>c0100
 | t01021=>c0101
 | t11001=>c1101
 | t11002=>c1102
 | t11012=>c1102
 | t11021=>c1101
 | t00101=>c0011
 | t00102=>c0012
 | t00110=>c0010
 | t00112=>c0012
 | t00120=>c0010
 | t00121=>c0011
 | t10101=>c1011
 | t10102=>c1012
 | t10112=>c1012
 | t10121=>c1011
 | t01101=>c0111
 | t01102=>c0112
 | t01110=>c0110
 | t01112=>c0112
 | t01120=>c0110
 | t01121=>c0111
 | t11101=>c1111
 | t11102=>c1112
 | t11112=>c1112
 | t11121=>c1111
 end.
Local Definition cap:FlagPresentation.
Proof. refine (Build_FlagPresentation V E src tgt F first last long _ _ _); intros []; reflexivity. Defined.
Local Definition functionsV `{Funext} (P:V->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xv00:P v00) (xv10:P v10) (xv11:P v11) (xv20:P v20) (xv21:P v21) (xe000:P e000) (xe001:P e001) (xe010:P e010) (xe011:P e011) (xe100:P e100) (xe101:P e101) (xe110:P e110) (xe111:P e111) (xe200:P e200) (xe201:P e201) (xe210:P e210) (xe211:P e211) (xf000:P f000) (xf100:P f100) (xf010:P f010) (xf110:P f110) (xf001:P f001) (xf101:P f101) (xf011:P f011) (xf111:P f111), Q (fun i => match i as j return P j with
 | v00=>xv00
 | v10=>xv10
 | v11=>xv11
 | v20=>xv20
 | v21=>xv21
 | e000=>xe000
 | e001=>xe001
 | e010=>xe010
 | e011=>xe011
 | e100=>xe100
 | e101=>xe101
 | e110=>xe110
 | e111=>xe111
 | e200=>xe200
 | e201=>xe201
 | e210=>xe210
 | e211=>xe211
 | f000=>xf000
 | f100=>xf100
 | f010=>xf010
 | f110=>xf110
 | f001=>xf001
 | f101=>xf101
 | f011=>xf011
 | f111=>xf111
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f v00) (f v10) (f v11) (f v20) (f v21) (f e000) (f e001) (f e010) (f e011) (f e100) (f e101) (f e110) (f e111) (f e200) (f e201) (f e210) (f e211) (f f000) (f f100) (f f010) (f f110) (f f001) (f f101) (f f011) (f f111))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsE `{Funext} (P:E->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xa0001:P a0001) (xa0002:P a0002) (xa0011:P a0011) (xa0012:P a0012) (xa0101:P a0101) (xa0102:P a0102) (xa0111:P a0111) (xa0112:P a0112) (xa1000:P a1000) (xa1002:P a1002) (xa1010:P a1010) (xa1012:P a1012) (xa1102:P a1102) (xa1112:P a1112) (xa2000:P a2000) (xa2001:P a2001) (xa2010:P a2010) (xa2011:P a2011) (xa2101:P a2101) (xa2111:P a2111) (xb0000:P b0000) (xc0000:P c0000) (xb0001:P b0001) (xc0001:P c0001) (xb0002:P b0002) (xc0002:P c0002) (xb1000:P b1000) (xb1001:P b1001) (xc1001:P c1001) (xb1002:P b1002) (xc1002:P c1002) (xb0100:P b0100) (xc0100:P c0100) (xb0101:P b0101) (xc0101:P c0101) (xb0102:P b0102) (xc0102:P c0102) (xb1100:P b1100) (xb1101:P b1101) (xc1101:P c1101) (xb1102:P b1102) (xc1102:P c1102) (xb0010:P b0010) (xc0010:P c0010) (xb0011:P b0011) (xc0011:P c0011) (xb0012:P b0012) (xc0012:P c0012) (xb1010:P b1010) (xb1011:P b1011) (xc1011:P c1011) (xb1012:P b1012) (xc1012:P c1012) (xb0110:P b0110) (xc0110:P c0110) (xb0111:P b0111) (xc0111:P c0111) (xb0112:P b0112) (xc0112:P c0112) (xb1110:P b1110) (xb1111:P b1111) (xc1111:P c1111) (xb1112:P b1112) (xc1112:P c1112), Q (fun i => match i as j return P j with
 | a0001=>xa0001
 | a0002=>xa0002
 | a0011=>xa0011
 | a0012=>xa0012
 | a0101=>xa0101
 | a0102=>xa0102
 | a0111=>xa0111
 | a0112=>xa0112
 | a1000=>xa1000
 | a1002=>xa1002
 | a1010=>xa1010
 | a1012=>xa1012
 | a1102=>xa1102
 | a1112=>xa1112
 | a2000=>xa2000
 | a2001=>xa2001
 | a2010=>xa2010
 | a2011=>xa2011
 | a2101=>xa2101
 | a2111=>xa2111
 | b0000=>xb0000
 | c0000=>xc0000
 | b0001=>xb0001
 | c0001=>xc0001
 | b0002=>xb0002
 | c0002=>xc0002
 | b1000=>xb1000
 | b1001=>xb1001
 | c1001=>xc1001
 | b1002=>xb1002
 | c1002=>xc1002
 | b0100=>xb0100
 | c0100=>xc0100
 | b0101=>xb0101
 | c0101=>xc0101
 | b0102=>xb0102
 | c0102=>xc0102
 | b1100=>xb1100
 | b1101=>xb1101
 | c1101=>xc1101
 | b1102=>xb1102
 | c1102=>xc1102
 | b0010=>xb0010
 | c0010=>xc0010
 | b0011=>xb0011
 | c0011=>xc0011
 | b0012=>xb0012
 | c0012=>xc0012
 | b1010=>xb1010
 | b1011=>xb1011
 | c1011=>xc1011
 | b1012=>xb1012
 | c1012=>xc1012
 | b0110=>xb0110
 | c0110=>xc0110
 | b0111=>xb0111
 | c0111=>xc0111
 | b0112=>xb0112
 | c0112=>xc0112
 | b1110=>xb1110
 | b1111=>xb1111
 | c1111=>xc1111
 | b1112=>xb1112
 | c1112=>xc1112
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f a0001) (f a0002) (f a0011) (f a0012) (f a0101) (f a0102) (f a0111) (f a0112) (f a1000) (f a1002) (f a1010) (f a1012) (f a1102) (f a1112) (f a2000) (f a2001) (f a2010) (f a2011) (f a2101) (f a2111) (f b0000) (f c0000) (f b0001) (f c0001) (f b0002) (f c0002) (f b1000) (f b1001) (f c1001) (f b1002) (f c1002) (f b0100) (f c0100) (f b0101) (f c0101) (f b0102) (f c0102) (f b1100) (f b1101) (f c1101) (f b1102) (f c1102) (f b0010) (f c0010) (f b0011) (f c0011) (f b0012) (f c0012) (f b1010) (f b1011) (f c1011) (f b1012) (f c1012) (f b0110) (f c0110) (f b0111) (f c0111) (f b0112) (f c0112) (f b1110) (f b1111) (f c1111) (f b1112) (f c1112))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsF `{Funext} (P:F->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xt00001:P t00001) (xt00002:P t00002) (xt00010:P t00010) (xt00012:P t00012) (xt00020:P t00020) (xt00021:P t00021) (xt10001:P t10001) (xt10002:P t10002) (xt10012:P t10012) (xt10021:P t10021) (xt01001:P t01001) (xt01002:P t01002) (xt01010:P t01010) (xt01012:P t01012) (xt01020:P t01020) (xt01021:P t01021) (xt11001:P t11001) (xt11002:P t11002) (xt11012:P t11012) (xt11021:P t11021) (xt00101:P t00101) (xt00102:P t00102) (xt00110:P t00110) (xt00112:P t00112) (xt00120:P t00120) (xt00121:P t00121) (xt10101:P t10101) (xt10102:P t10102) (xt10112:P t10112) (xt10121:P t10121) (xt01101:P t01101) (xt01102:P t01102) (xt01110:P t01110) (xt01112:P t01112) (xt01120:P t01120) (xt01121:P t01121) (xt11101:P t11101) (xt11102:P t11102) (xt11112:P t11112) (xt11121:P t11121), Q (fun i => match i as j return P j with
 | t00001=>xt00001
 | t00002=>xt00002
 | t00010=>xt00010
 | t00012=>xt00012
 | t00020=>xt00020
 | t00021=>xt00021
 | t10001=>xt10001
 | t10002=>xt10002
 | t10012=>xt10012
 | t10021=>xt10021
 | t01001=>xt01001
 | t01002=>xt01002
 | t01010=>xt01010
 | t01012=>xt01012
 | t01020=>xt01020
 | t01021=>xt01021
 | t11001=>xt11001
 | t11002=>xt11002
 | t11012=>xt11012
 | t11021=>xt11021
 | t00101=>xt00101
 | t00102=>xt00102
 | t00110=>xt00110
 | t00112=>xt00112
 | t00120=>xt00120
 | t00121=>xt00121
 | t10101=>xt10101
 | t10102=>xt10102
 | t10112=>xt10112
 | t10121=>xt10121
 | t01101=>xt01101
 | t01102=>xt01102
 | t01110=>xt01110
 | t01112=>xt01112
 | t01120=>xt01120
 | t01121=>xt01121
 | t11101=>xt11101
 | t11102=>xt11102
 | t11112=>xt11112
 | t11121=>xt11121
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f t00001) (f t00002) (f t00010) (f t00012) (f t00020) (f t00021) (f t10001) (f t10002) (f t10012) (f t10021) (f t01001) (f t01002) (f t01010) (f t01012) (f t01020) (f t01021) (f t11001) (f t11002) (f t11012) (f t11021) (f t00101) (f t00102) (f t00110) (f t00112) (f t00120) (f t00121) (f t10101) (f t10102) (f t10112) (f t10121) (f t01101) (f t01102) (f t01110) (f t01112) (f t01120) (f t01121) (f t11101) (f t11102) (f t11112) (f t11121))). apply path_forall. intros []; reflexivity. Defined.
Local Definition point_labels {Y:Type}(y:Y): flag_cells cap Y.
Proof. exists (fun i=>match i return Y with | v00=>y | v10=>y | v11=>y | v20=>y | v21=>y | e000=>y | e001=>y | e010=>y | e011=>y | e100=>y | e101=>y | e110=>y | e111=>y | e200=>y | e201=>y | e210=>y | e211=>y | f000=>y | f100=>y | f010=>y | f110=>y | f001=>y | f101=>y | f011=>y | f111=>y end). unshelve eexists; intros []; reflexivity. Defined.
Local Definition labels_contract `{Funext} (Y:Type)(c:flag_cells cap Y):c=point_labels (c.1 v00).
Proof. destruct c as [v [e t]]. revert t. revert e. revert v.
 snapply functionsV. intros xv00 xv10 xv11 xv20 xv21 xe000 xe001 xe010 xe011 xe100 xe101 xe110 xe111 xe200 xe201 xe210 xe211 xf000 xf100 xf010 xf110 xf001 xf101 xf011 xf111.
 snapply functionsE. intros pa0001 pa0002 pa0011 pa0012 pa0101 pa0102 pa0111 pa0112 pa1000 pa1002 pa1010 pa1012 pa1102 pa1112 pa2000 pa2001 pa2010 pa2011 pa2101 pa2111 pb0000 pc0000 pb0001 pc0001 pb0002 pc0002 pb1000 pb1001 pc1001 pb1002 pc1002 pb0100 pc0100 pb0101 pc0101 pb0102 pc0102 pb1100 pb1101 pc1101 pb1102 pc1102 pb0010 pc0010 pb0011 pc0011 pb0012 pc0012 pb1010 pb1011 pc1011 pb1012 pc1012 pb0110 pc0110 pb0111 pc0111 pb0112 pc0112 pb1110 pb1111 pc1111 pb1112 pc1112.
 snapply functionsF. intros qt00001 qt00002 qt00010 qt00012 qt00020 qt00021 qt10001 qt10002 qt10012 qt10021 qt01001 qt01002 qt01010 qt01012 qt01020 qt01021 qt11001 qt11002 qt11012 qt11021 qt00101 qt00102 qt00110 qt00112 qt00120 qt00121 qt10101 qt10102 qt10112 qt10121 qt01101 qt01102 qt01110 qt01112 qt01120 qt01121 qt11101 qt11102 qt11112 qt11121.
 change (xv10=xe000) in pa0001.
 change (xv20=xe000) in pa0002.
 change (xv10=xe001) in pa0011.
 change (xv21=xe001) in pa0012.
 change (xv11=xe010) in pa0101.
 change (xv20=xe010) in pa0102.
 change (xv11=xe011) in pa0111.
 change (xv21=xe011) in pa0112.
 change (xv00=xe100) in pa1000.
 change (xv20=xe100) in pa1002.
 change (xv00=xe101) in pa1010.
 change (xv21=xe101) in pa1012.
 change (xv20=xe110) in pa1102.
 change (xv21=xe111) in pa1112.
 change (xv00=xe200) in pa2000.
 change (xv10=xe200) in pa2001.
 change (xv00=xe201) in pa2010.
 change (xv11=xe201) in pa2011.
 change (xv10=xe210) in pa2101.
 change (xv11=xe211) in pa2111.
 change (xe000=xf000) in pb0000.
 change (xv00=xf000) in pc0000.
 change (xe100=xf000) in pb0001.
 change (xv10=xf000) in pc0001.
 change (xe200=xf000) in pb0002.
 change (xv20=xf000) in pc0002.
 change (xe000=xf100) in pb1000.
 change (xe110=xf100) in pb1001.
 change (xv10=xf100) in pc1001.
 change (xe210=xf100) in pb1002.
 change (xv20=xf100) in pc1002.
 change (xe010=xf010) in pb0100.
 change (xv00=xf010) in pc0100.
 change (xe100=xf010) in pb0101.
 change (xv11=xf010) in pc0101.
 change (xe201=xf010) in pb0102.
 change (xv20=xf010) in pc0102.
 change (xe010=xf110) in pb1100.
 change (xe110=xf110) in pb1101.
 change (xv11=xf110) in pc1101.
 change (xe211=xf110) in pb1102.
 change (xv20=xf110) in pc1102.
 change (xe001=xf001) in pb0010.
 change (xv00=xf001) in pc0010.
 change (xe101=xf001) in pb0011.
 change (xv10=xf001) in pc0011.
 change (xe200=xf001) in pb0012.
 change (xv21=xf001) in pc0012.
 change (xe001=xf101) in pb1010.
 change (xe111=xf101) in pb1011.
 change (xv10=xf101) in pc1011.
 change (xe210=xf101) in pb1012.
 change (xv21=xf101) in pc1012.
 change (xe011=xf011) in pb0110.
 change (xv00=xf011) in pc0110.
 change (xe101=xf011) in pb0111.
 change (xv11=xf011) in pc0111.
 change (xe201=xf011) in pb0112.
 change (xv21=xf011) in pc0112.
 change (xe011=xf111) in pb1110.
 change (xe111=xf111) in pb1111.
 change (xv11=xf111) in pc1111.
 change (xe211=xf111) in pb1112.
 change (xv21=xf111) in pc1112.
 change (FlagCells.triangle_relation pa0001 pb0000 pc0001) in qt00001.
 change (FlagCells.triangle_relation pa0002 pb0000 pc0002) in qt00002.
 change (FlagCells.triangle_relation pa1000 pb0001 pc0000) in qt00010.
 change (FlagCells.triangle_relation pa1002 pb0001 pc0002) in qt00012.
 change (FlagCells.triangle_relation pa2000 pb0002 pc0000) in qt00020.
 change (FlagCells.triangle_relation pa2001 pb0002 pc0001) in qt00021.
 change (FlagCells.triangle_relation pa0001 pb1000 pc1001) in qt10001.
 change (FlagCells.triangle_relation pa0002 pb1000 pc1002) in qt10002.
 change (FlagCells.triangle_relation pa1102 pb1001 pc1002) in qt10012.
 change (FlagCells.triangle_relation pa2101 pb1002 pc1001) in qt10021.
 change (FlagCells.triangle_relation pa0101 pb0100 pc0101) in qt01001.
 change (FlagCells.triangle_relation pa0102 pb0100 pc0102) in qt01002.
 change (FlagCells.triangle_relation pa1000 pb0101 pc0100) in qt01010.
 change (FlagCells.triangle_relation pa1002 pb0101 pc0102) in qt01012.
 change (FlagCells.triangle_relation pa2010 pb0102 pc0100) in qt01020.
 change (FlagCells.triangle_relation pa2011 pb0102 pc0101) in qt01021.
 change (FlagCells.triangle_relation pa0101 pb1100 pc1101) in qt11001.
 change (FlagCells.triangle_relation pa0102 pb1100 pc1102) in qt11002.
 change (FlagCells.triangle_relation pa1102 pb1101 pc1102) in qt11012.
 change (FlagCells.triangle_relation pa2111 pb1102 pc1101) in qt11021.
 change (FlagCells.triangle_relation pa0011 pb0010 pc0011) in qt00101.
 change (FlagCells.triangle_relation pa0012 pb0010 pc0012) in qt00102.
 change (FlagCells.triangle_relation pa1010 pb0011 pc0010) in qt00110.
 change (FlagCells.triangle_relation pa1012 pb0011 pc0012) in qt00112.
 change (FlagCells.triangle_relation pa2000 pb0012 pc0010) in qt00120.
 change (FlagCells.triangle_relation pa2001 pb0012 pc0011) in qt00121.
 change (FlagCells.triangle_relation pa0011 pb1010 pc1011) in qt10101.
 change (FlagCells.triangle_relation pa0012 pb1010 pc1012) in qt10102.
 change (FlagCells.triangle_relation pa1112 pb1011 pc1012) in qt10112.
 change (FlagCells.triangle_relation pa2101 pb1012 pc1011) in qt10121.
 change (FlagCells.triangle_relation pa0111 pb0110 pc0111) in qt01101.
 change (FlagCells.triangle_relation pa0112 pb0110 pc0112) in qt01102.
 change (FlagCells.triangle_relation pa1010 pb0111 pc0110) in qt01110.
 change (FlagCells.triangle_relation pa1012 pb0111 pc0112) in qt01112.
 change (FlagCells.triangle_relation pa2010 pb0112 pc0110) in qt01120.
 change (FlagCells.triangle_relation pa2011 pb0112 pc0111) in qt01121.
 change (FlagCells.triangle_relation pa0111 pb1110 pc1111) in qt11101.
 change (FlagCells.triangle_relation pa0112 pb1110 pc1112) in qt11102.
 change (FlagCells.triangle_relation pa1112 pb1111 pc1112) in qt11112.
 change (FlagCells.triangle_relation pa2111 pb1112 pc1111) in qt11121.
 destruct pa1000.
 destruct pa1002.
 destruct pa0002.
 destruct pa0001.
 destruct pa0011.
 destruct pa0012.
 destruct pa0102.
 destruct pa0101.
 destruct pa0111.
 destruct pa1010.
 destruct pa1102.
 destruct pa1112.
 destruct pa2000.
 destruct pa2010.
 destruct pa2101.
 destruct pa2111.
 destruct pb0000.
 destruct pb1000.
 destruct pb0100.
 destruct pb1100.
 destruct pb0010.
 destruct pb1010.
 destruct pb0110.
 destruct pb1110.
 move qt00001 before pc0001. revert dependent pc0001. snapply (erase_triangle_edge (inr tt)). intro qt00021.
 move qt00002 before pc0002. revert dependent pc0002. snapply (erase_triangle_edge (inr tt)). intro qt00012.
 move qt00012 before pb0001. revert dependent pb0001. snapply (erase_triangle_edge (inl false)). intro qt00010.
 move qt00010 before pc0000. revert dependent pc0000. snapply (erase_triangle_edge (inr tt)). intro qt00020.
 move qt00020 before pb0002. revert dependent pb0002. snapply (erase_triangle_edge (inl false)). intro qt00021.
 move qt00021 before pa2001. revert dependent pa2001. snapply (erase_triangle_edge (inl true)). intro qt00121.
 move qt10001 before pc1001. revert dependent pc1001. snapply (erase_triangle_edge (inr tt)). intro qt10021.
 move qt10002 before pc1002. revert dependent pc1002. snapply (erase_triangle_edge (inr tt)). intro qt10012.
 move qt10012 before pb1001. revert dependent pb1001. snapply (erase_triangle_edge (inl false)).
 move qt10021 before pb1002. revert dependent pb1002. snapply (erase_triangle_edge (inl false)).
 move qt01001 before pc0101. revert dependent pc0101. snapply (erase_triangle_edge (inr tt)). intro qt01021.
 move qt01002 before pc0102. revert dependent pc0102. snapply (erase_triangle_edge (inr tt)). intro qt01012.
 move qt01012 before pb0101. revert dependent pb0101. snapply (erase_triangle_edge (inl false)). intro qt01010.
 move qt01010 before pc0100. revert dependent pc0100. snapply (erase_triangle_edge (inr tt)). intro qt01020.
 move qt01020 before pb0102. revert dependent pb0102. snapply (erase_triangle_edge (inl false)). intro qt01021.
 move qt01021 before pa2011. revert dependent pa2011. snapply (erase_triangle_edge (inl true)). intro qt01121.
 move qt11001 before pc1101. revert dependent pc1101. snapply (erase_triangle_edge (inr tt)). intro qt11021.
 move qt11002 before pc1102. revert dependent pc1102. snapply (erase_triangle_edge (inr tt)). intro qt11012.
 move qt11012 before pb1101. revert dependent pb1101. snapply (erase_triangle_edge (inl false)).
 move qt11021 before pb1102. revert dependent pb1102. snapply (erase_triangle_edge (inl false)).
 move qt00101 before pc0011. revert dependent pc0011. snapply (erase_triangle_edge (inr tt)). intro qt00121.
 move qt00102 before pc0012. revert dependent pc0012. snapply (erase_triangle_edge (inr tt)). intro qt00112.
 move qt00121 before pb0012. revert dependent pb0012. snapply (erase_triangle_edge (inl false)). intro qt00120.
 move qt00120 before pc0010. revert dependent pc0010. snapply (erase_triangle_edge (inr tt)). intro qt00110.
 move qt00110 before pb0011. revert dependent pb0011. snapply (erase_triangle_edge (inl false)). intro qt00112.
 move qt00112 before pa1012. revert dependent pa1012. snapply (erase_triangle_edge (inl true)). intro qt01112.
 move qt10101 before pc1011. revert dependent pc1011. snapply (erase_triangle_edge (inr tt)). intro qt10121.
 move qt10102 before pc1012. revert dependent pc1012. snapply (erase_triangle_edge (inr tt)). intro qt10112.
 move qt10112 before pb1011. revert dependent pb1011. snapply (erase_triangle_edge (inl false)).
 move qt10121 before pb1012. revert dependent pb1012. snapply (erase_triangle_edge (inl false)).
 move qt01101 before pc0111. revert dependent pc0111. snapply (erase_triangle_edge (inr tt)). intro qt01121.
 move qt01121 before pb0112. revert dependent pb0112. snapply (erase_triangle_edge (inl false)). intro qt01120.
 move qt01120 before pc0110. revert dependent pc0110. snapply (erase_triangle_edge (inr tt)). intro qt01110.
 move qt01110 before pb0111. revert dependent pb0111. snapply (erase_triangle_edge (inl false)). intro qt01112.
 move qt01112 before pc0112. revert dependent pc0112. snapply (erase_triangle_edge (inr tt)). intro qt01102.
 move qt01102 before pa0112. revert dependent pa0112. snapply (erase_triangle_edge (inl true)). intro qt11102.
 move qt11101 before pc1111. revert dependent pc1111. snapply (erase_triangle_edge (inr tt)). intro qt11121.
 move qt11102 before pc1112. revert dependent pc1112. snapply (erase_triangle_edge (inr tt)). intro qt11112.
 move qt11112 before pb1111. revert dependent pb1111. snapply (erase_triangle_edge (inl false)).
 move qt11121 before pb1112. revert dependent pb1112. snapply (erase_triangle_edge (inl false)).
 reflexivity. Qed.
Local Definition cap_contract `{Funext}:Contr (flag_realization cap).
Proof. pose (root:=@pushl _ _ _ (FlagCells.boundary_loop cap) (@fst F Circle) (coeq v00)). refine (Build_Contr _ root _). assert (p:const root=idmap). { apply (equiv_inj (flag_cells_equiv cap _)). exact (labels_contract _ (flag_cells_equiv cap _ (const root)) @ (labels_contract _ (flag_cells_equiv cap _ idmap))^). } exact (ap10 p). Qed.
Definition closed_vertex (v:UnitVertex):Bool := match v with
 | V_v00=>true
 | V_v01=>false
 | V_v10=>true
 | V_v11=>true
 | V_v20=>true
 | V_v21=>true
 | V_e000=>true
 | V_e001=>true
 | V_e010=>true
 | V_e011=>true
 | V_e100=>true
 | V_e101=>true
 | V_e110=>true
 | V_e111=>true
 | V_e200=>true
 | V_e201=>true
 | V_e210=>true
 | V_e211=>true
 | V_f000=>true
 | V_f100=>true
 | V_f010=>true
 | V_f110=>true
 | V_f001=>true
 | V_f101=>true
 | V_f011=>true
 | V_f111=>true
 end.
Local Definition P:=flag_subcomplex full_presentation closed_vertex.
Local Definition includeV (x:V):flag_vertex P.
Proof. destruct x.
 - exists (V_v00). reflexivity.
 - exists (V_v10). reflexivity.
 - exists (V_v11). reflexivity.
 - exists (V_v20). reflexivity.
 - exists (V_v21). reflexivity.
 - exists (V_e000). reflexivity.
 - exists (V_e001). reflexivity.
 - exists (V_e010). reflexivity.
 - exists (V_e011). reflexivity.
 - exists (V_e100). reflexivity.
 - exists (V_e101). reflexivity.
 - exists (V_e110). reflexivity.
 - exists (V_e111). reflexivity.
 - exists (V_e200). reflexivity.
 - exists (V_e201). reflexivity.
 - exists (V_e210). reflexivity.
 - exists (V_e211). reflexivity.
 - exists (V_f000). reflexivity.
 - exists (V_f100). reflexivity.
 - exists (V_f010). reflexivity.
 - exists (V_f110). reflexivity.
 - exists (V_f001). reflexivity.
 - exists (V_f101). reflexivity.
 - exists (V_f011). reflexivity.
 - exists (V_f111). reflexivity.
Defined.
Local Definition selectV (x:flag_vertex P):V.
Proof. destruct x as [x p]. destruct x.
 - exact v00.
 - first [discriminate p].
 - exact v10.
 - exact v11.
 - exact v20.
 - exact v21.
 - exact e000.
 - exact e001.
 - exact e010.
 - exact e011.
 - exact e100.
 - exact e101.
 - exact e110.
 - exact e111.
 - exact e200.
 - exact e201.
 - exact e210.
 - exact e211.
 - exact f000.
 - exact f100.
 - exact f010.
 - exact f110.
 - exact f001.
 - exact f101.
 - exact f011.
 - exact f111.
Defined.
Local Definition enumV : V<~>flag_vertex P.
Proof. refine (equiv_adjointify includeV selectV _ _).
 - intros [x p]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p ].
 - intros []; reflexivity. Defined.
Local Definition includeE (x:E):flag_edge P.
Proof. destruct x.
 - exists (E_a0001). split; reflexivity.
 - exists (E_a0002). split; reflexivity.
 - exists (E_a0011). split; reflexivity.
 - exists (E_a0012). split; reflexivity.
 - exists (E_a0101). split; reflexivity.
 - exists (E_a0102). split; reflexivity.
 - exists (E_a0111). split; reflexivity.
 - exists (E_a0112). split; reflexivity.
 - exists (E_a1000). split; reflexivity.
 - exists (E_a1002). split; reflexivity.
 - exists (E_a1010). split; reflexivity.
 - exists (E_a1012). split; reflexivity.
 - exists (E_a1102). split; reflexivity.
 - exists (E_a1112). split; reflexivity.
 - exists (E_a2000). split; reflexivity.
 - exists (E_a2001). split; reflexivity.
 - exists (E_a2010). split; reflexivity.
 - exists (E_a2011). split; reflexivity.
 - exists (E_a2101). split; reflexivity.
 - exists (E_a2111). split; reflexivity.
 - exists (E_b0000). split; reflexivity.
 - exists (E_c0000). split; reflexivity.
 - exists (E_b0001). split; reflexivity.
 - exists (E_c0001). split; reflexivity.
 - exists (E_b0002). split; reflexivity.
 - exists (E_c0002). split; reflexivity.
 - exists (E_b1000). split; reflexivity.
 - exists (E_b1001). split; reflexivity.
 - exists (E_c1001). split; reflexivity.
 - exists (E_b1002). split; reflexivity.
 - exists (E_c1002). split; reflexivity.
 - exists (E_b0100). split; reflexivity.
 - exists (E_c0100). split; reflexivity.
 - exists (E_b0101). split; reflexivity.
 - exists (E_c0101). split; reflexivity.
 - exists (E_b0102). split; reflexivity.
 - exists (E_c0102). split; reflexivity.
 - exists (E_b1100). split; reflexivity.
 - exists (E_b1101). split; reflexivity.
 - exists (E_c1101). split; reflexivity.
 - exists (E_b1102). split; reflexivity.
 - exists (E_c1102). split; reflexivity.
 - exists (E_b0010). split; reflexivity.
 - exists (E_c0010). split; reflexivity.
 - exists (E_b0011). split; reflexivity.
 - exists (E_c0011). split; reflexivity.
 - exists (E_b0012). split; reflexivity.
 - exists (E_c0012). split; reflexivity.
 - exists (E_b1010). split; reflexivity.
 - exists (E_b1011). split; reflexivity.
 - exists (E_c1011). split; reflexivity.
 - exists (E_b1012). split; reflexivity.
 - exists (E_c1012). split; reflexivity.
 - exists (E_b0110). split; reflexivity.
 - exists (E_c0110). split; reflexivity.
 - exists (E_b0111). split; reflexivity.
 - exists (E_c0111). split; reflexivity.
 - exists (E_b0112). split; reflexivity.
 - exists (E_c0112). split; reflexivity.
 - exists (E_b1110). split; reflexivity.
 - exists (E_b1111). split; reflexivity.
 - exists (E_c1111). split; reflexivity.
 - exists (E_b1112). split; reflexivity.
 - exists (E_c1112). split; reflexivity.
Defined.
Local Definition selectE (x:flag_edge P):E.
Proof. destruct x as [x [p q]]. destruct x.
 - exact a0001.
 - exact a0002.
 - exact a0011.
 - exact a0012.
 - exact a0101.
 - exact a0102.
 - exact a0111.
 - exact a0112.
 - exact a1000.
 - exact a1002.
 - exact a1010.
 - exact a1012.
 - first [discriminate p|discriminate q].
 - exact a1102.
 - first [discriminate p|discriminate q].
 - exact a1112.
 - exact a2000.
 - exact a2001.
 - exact a2010.
 - exact a2011.
 - first [discriminate p|discriminate q].
 - exact a2101.
 - first [discriminate p|discriminate q].
 - exact a2111.
 - exact b0000.
 - exact c0000.
 - exact b0001.
 - exact c0001.
 - exact b0002.
 - exact c0002.
 - exact b1000.
 - first [discriminate p|discriminate q].
 - exact b1001.
 - exact c1001.
 - exact b1002.
 - exact c1002.
 - exact b0100.
 - exact c0100.
 - exact b0101.
 - exact c0101.
 - exact b0102.
 - exact c0102.
 - exact b1100.
 - first [discriminate p|discriminate q].
 - exact b1101.
 - exact c1101.
 - exact b1102.
 - exact c1102.
 - exact b0010.
 - exact c0010.
 - exact b0011.
 - exact c0011.
 - exact b0012.
 - exact c0012.
 - exact b1010.
 - first [discriminate p|discriminate q].
 - exact b1011.
 - exact c1011.
 - exact b1012.
 - exact c1012.
 - exact b0110.
 - exact c0110.
 - exact b0111.
 - exact c0111.
 - exact b0112.
 - exact c0112.
 - exact b1110.
 - first [discriminate p|discriminate q].
 - exact b1111.
 - exact c1111.
 - exact b1112.
 - exact c1112.
Defined.
Local Definition enumE : E<~>flag_edge P.
Proof. refine (equiv_adjointify includeE selectE _ _).
 - intros [x [p q]]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q ].
 - intros []; reflexivity. Defined.
Local Definition includeF (x:F):flag_triangle P.
Proof. destruct x.
 - exists (inr tt). repeat split; reflexivity.
 - exists (inl F_t00002). repeat split; reflexivity.
 - exists (inl F_t00010). repeat split; reflexivity.
 - exists (inl F_t00012). repeat split; reflexivity.
 - exists (inl F_t00020). repeat split; reflexivity.
 - exists (inl F_t00021). repeat split; reflexivity.
 - exists (inl F_t10001). repeat split; reflexivity.
 - exists (inl F_t10002). repeat split; reflexivity.
 - exists (inl F_t10012). repeat split; reflexivity.
 - exists (inl F_t10021). repeat split; reflexivity.
 - exists (inl F_t01001). repeat split; reflexivity.
 - exists (inl F_t01002). repeat split; reflexivity.
 - exists (inl F_t01010). repeat split; reflexivity.
 - exists (inl F_t01012). repeat split; reflexivity.
 - exists (inl F_t01020). repeat split; reflexivity.
 - exists (inl F_t01021). repeat split; reflexivity.
 - exists (inl F_t11001). repeat split; reflexivity.
 - exists (inl F_t11002). repeat split; reflexivity.
 - exists (inl F_t11012). repeat split; reflexivity.
 - exists (inl F_t11021). repeat split; reflexivity.
 - exists (inl F_t00101). repeat split; reflexivity.
 - exists (inl F_t00102). repeat split; reflexivity.
 - exists (inl F_t00110). repeat split; reflexivity.
 - exists (inl F_t00112). repeat split; reflexivity.
 - exists (inl F_t00120). repeat split; reflexivity.
 - exists (inl F_t00121). repeat split; reflexivity.
 - exists (inl F_t10101). repeat split; reflexivity.
 - exists (inl F_t10102). repeat split; reflexivity.
 - exists (inl F_t10112). repeat split; reflexivity.
 - exists (inl F_t10121). repeat split; reflexivity.
 - exists (inl F_t01101). repeat split; reflexivity.
 - exists (inl F_t01102). repeat split; reflexivity.
 - exists (inl F_t01110). repeat split; reflexivity.
 - exists (inl F_t01112). repeat split; reflexivity.
 - exists (inl F_t01120). repeat split; reflexivity.
 - exists (inl F_t01121). repeat split; reflexivity.
 - exists (inl F_t11101). repeat split; reflexivity.
 - exists (inl F_t11102). repeat split; reflexivity.
 - exists (inl F_t11112). repeat split; reflexivity.
 - exists (inl F_t11121). repeat split; reflexivity.
Defined.
Local Definition selectF (x:flag_triangle P):F.
Proof. destruct x as [x [p [q u]]]. destruct x as [[]|[]].
 - exact t00002.
 - exact t00010.
 - exact t00012.
 - exact t00020.
 - exact t00021.
 - exact t10001.
 - exact t10002.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t10012.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t10021.
 - exact t01001.
 - exact t01002.
 - exact t01010.
 - exact t01012.
 - exact t01020.
 - exact t01021.
 - exact t11001.
 - exact t11002.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11012.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11021.
 - exact t00101.
 - exact t00102.
 - exact t00110.
 - exact t00112.
 - exact t00120.
 - exact t00121.
 - exact t10101.
 - exact t10102.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t10112.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t10121.
 - exact t01101.
 - exact t01102.
 - exact t01110.
 - exact t01112.
 - exact t01120.
 - exact t01121.
 - exact t11101.
 - exact t11102.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11112.
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11121.
 - exact t00001.
Defined.
Local Definition enumF : F<~>flag_triangle P.
Proof. refine (equiv_adjointify includeF selectF _ _).
 - intros [x [p [q u]]]. destruct x as [[]|[]]; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q | discriminate u].
 - intros []; reflexivity. Defined.
Local Definition cells_chart `{Univalence}:cap=P.
Proof. refine (SignedFlags.presentation_path cap P enumV enumE enumF _ _ _ _ _ _).1. all:try (intros [];apply path_sigma_hprop;reflexivity). apply hset_decpaths. intros x y. destruct x,y; first [left;reflexivity|right;discriminate]. Defined.
Definition closed_cap_contract `{Univalence}:Contr (flag_realization (flag_subcomplex full_presentation closed_vertex)) := transport (fun T=>Contr (flag_realization T)) cells_chart cap_contract.
End CornerMinus.

Module MiddlePlus.
Inductive V := v11 | v21 | e011 | f011 | f111.
Inductive E := a0111 | a0112 | b0110 | c0111 | c0112 | b1110 | c1111 | c1112.
Inductive F := t01101 | t01102 | t11101 | t11102.
Local Definition src (x:E):V := match x with
 | a0111=>v11
 | a0112=>v21
 | b0110=>e011
 | c0111=>v11
 | c0112=>v21
 | b1110=>e011
 | c1111=>v11
 | c1112=>v21
 end.
Local Definition tgt (x:E):V := match x with
 | a0111=>e011
 | a0112=>e011
 | b0110=>f011
 | c0111=>f011
 | c0112=>f011
 | b1110=>f111
 | c1111=>f111
 | c1112=>f111
 end.
Local Definition first (x:F):E := match x with
 | t01101=>a0111
 | t01102=>a0112
 | t11101=>a0111
 | t11102=>a0112
 end.
Local Definition last (x:F):E := match x with
 | t01101=>b0110
 | t01102=>b0110
 | t11101=>b1110
 | t11102=>b1110
 end.
Local Definition long (x:F):E := match x with
 | t01101=>c0111
 | t01102=>c0112
 | t11101=>c1111
 | t11102=>c1112
 end.
Local Definition cap:FlagPresentation.
Proof. refine (Build_FlagPresentation V E src tgt F first last long _ _ _); intros []; reflexivity. Defined.
Local Definition functionsV `{Funext} (P:V->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xv11:P v11) (xv21:P v21) (xe011:P e011) (xf011:P f011) (xf111:P f111), Q (fun i => match i as j return P j with
 | v11=>xv11
 | v21=>xv21
 | e011=>xe011
 | f011=>xf011
 | f111=>xf111
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f v11) (f v21) (f e011) (f f011) (f f111))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsE `{Funext} (P:E->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xa0111:P a0111) (xa0112:P a0112) (xb0110:P b0110) (xc0111:P c0111) (xc0112:P c0112) (xb1110:P b1110) (xc1111:P c1111) (xc1112:P c1112), Q (fun i => match i as j return P j with
 | a0111=>xa0111
 | a0112=>xa0112
 | b0110=>xb0110
 | c0111=>xc0111
 | c0112=>xc0112
 | b1110=>xb1110
 | c1111=>xc1111
 | c1112=>xc1112
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f a0111) (f a0112) (f b0110) (f c0111) (f c0112) (f b1110) (f c1111) (f c1112))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsF `{Funext} (P:F->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xt01101:P t01101) (xt01102:P t01102) (xt11101:P t11101) (xt11102:P t11102), Q (fun i => match i as j return P j with
 | t01101=>xt01101
 | t01102=>xt01102
 | t11101=>xt11101
 | t11102=>xt11102
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f t01101) (f t01102) (f t11101) (f t11102))). apply path_forall. intros []; reflexivity. Defined.
Local Definition point_labels {Y:Type}(y:Y): flag_cells cap Y.
Proof. exists (fun i=>match i return Y with | v11=>y | v21=>y | e011=>y | f011=>y | f111=>y end). unshelve eexists; intros []; reflexivity. Defined.
Local Definition labels_contract `{Funext} (Y:Type)(c:flag_cells cap Y):c=point_labels (c.1 v11).
Proof. destruct c as [v [e t]]. revert t. revert e. revert v.
 snapply functionsV. intros xv11 xv21 xe011 xf011 xf111.
 snapply functionsE. intros pa0111 pa0112 pb0110 pc0111 pc0112 pb1110 pc1111 pc1112.
 snapply functionsF. intros qt01101 qt01102 qt11101 qt11102.
 change (xv11=xe011) in pa0111.
 change (xv21=xe011) in pa0112.
 change (xe011=xf011) in pb0110.
 change (xv11=xf011) in pc0111.
 change (xv21=xf011) in pc0112.
 change (xe011=xf111) in pb1110.
 change (xv11=xf111) in pc1111.
 change (xv21=xf111) in pc1112.
 change (FlagCells.triangle_relation pa0111 pb0110 pc0111) in qt01101.
 change (FlagCells.triangle_relation pa0112 pb0110 pc0112) in qt01102.
 change (FlagCells.triangle_relation pa0111 pb1110 pc1111) in qt11101.
 change (FlagCells.triangle_relation pa0112 pb1110 pc1112) in qt11102.
 destruct pa0111.
 destruct pa0112.
 destruct pb0110.
 destruct pb1110.
 move qt01101 before pc0111. revert dependent pc0111. snapply (erase_triangle_edge (inr tt)).
 move qt01102 before pc0112. revert dependent pc0112. snapply (erase_triangle_edge (inr tt)).
 move qt11101 before pc1111. revert dependent pc1111. snapply (erase_triangle_edge (inr tt)).
 move qt11102 before pc1112. revert dependent pc1112. snapply (erase_triangle_edge (inr tt)).
 reflexivity. Qed.
Local Definition cap_contract `{Funext}:Contr (flag_realization cap).
Proof. pose (root:=@pushl _ _ _ (FlagCells.boundary_loop cap) (@fst F Circle) (coeq v11)). refine (Build_Contr _ root _). assert (p:const root=idmap). { apply (equiv_inj (flag_cells_equiv cap _)). exact (labels_contract _ (flag_cells_equiv cap _ (const root)) @ (labels_contract _ (flag_cells_equiv cap _ idmap))^). } exact (ap10 p). Qed.
Definition closed_vertex (v:UnitVertex):Bool := match v with
 | V_v00=>false
 | V_v01=>false
 | V_v10=>false
 | V_v11=>true
 | V_v20=>false
 | V_v21=>true
 | V_e000=>false
 | V_e001=>false
 | V_e010=>false
 | V_e011=>true
 | V_e100=>false
 | V_e101=>false
 | V_e110=>false
 | V_e111=>false
 | V_e200=>false
 | V_e201=>false
 | V_e210=>false
 | V_e211=>false
 | V_f000=>false
 | V_f100=>false
 | V_f010=>false
 | V_f110=>false
 | V_f001=>false
 | V_f101=>false
 | V_f011=>true
 | V_f111=>true
 end.
Local Definition P:=flag_subcomplex full_presentation closed_vertex.
Local Definition includeV (x:V):flag_vertex P.
Proof. destruct x.
 - exists (V_v11). reflexivity.
 - exists (V_v21). reflexivity.
 - exists (V_e011). reflexivity.
 - exists (V_f011). reflexivity.
 - exists (V_f111). reflexivity.
Defined.
Local Definition selectV (x:flag_vertex P):V.
Proof. destruct x as [x p]. destruct x.
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - exact v11.
 - first [discriminate p].
 - exact v21.
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - exact e011.
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - exact f011.
 - exact f111.
Defined.
Local Definition enumV : V<~>flag_vertex P.
Proof. refine (equiv_adjointify includeV selectV _ _).
 - intros [x p]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p ].
 - intros []; reflexivity. Defined.
Local Definition includeE (x:E):flag_edge P.
Proof. destruct x.
 - exists (E_a0111). split; reflexivity.
 - exists (E_a0112). split; reflexivity.
 - exists (E_b0110). split; reflexivity.
 - exists (E_c0111). split; reflexivity.
 - exists (E_c0112). split; reflexivity.
 - exists (E_b1110). split; reflexivity.
 - exists (E_c1111). split; reflexivity.
 - exists (E_c1112). split; reflexivity.
Defined.
Local Definition selectE (x:flag_edge P):E.
Proof. destruct x as [x [p q]]. destruct x.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact a0111.
 - exact a0112.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact b0110.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact c0111.
 - first [discriminate p|discriminate q].
 - exact c0112.
 - exact b1110.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact c1111.
 - first [discriminate p|discriminate q].
 - exact c1112.
Defined.
Local Definition enumE : E<~>flag_edge P.
Proof. refine (equiv_adjointify includeE selectE _ _).
 - intros [x [p q]]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q ].
 - intros []; reflexivity. Defined.
Local Definition includeF (x:F):flag_triangle P.
Proof. destruct x.
 - exists (inl F_t01101). repeat split; reflexivity.
 - exists (inl F_t01102). repeat split; reflexivity.
 - exists (inl F_t11101). repeat split; reflexivity.
 - exists (inl F_t11102). repeat split; reflexivity.
Defined.
Local Definition selectF (x:flag_triangle P):F.
Proof. destruct x as [x [p [q u]]]. destruct x as [[]|[]].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t01101.
 - exact t01102.
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11101.
 - exact t11102.
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
Defined.
Local Definition enumF : F<~>flag_triangle P.
Proof. refine (equiv_adjointify includeF selectF _ _).
 - intros [x [p [q u]]]. destruct x as [[]|[]]; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q | discriminate u].
 - intros []; reflexivity. Defined.
Local Definition cells_chart `{Univalence}:cap=P.
Proof. refine (SignedFlags.presentation_path cap P enumV enumE enumF _ _ _ _ _ _).1. all:try (intros [];apply path_sigma_hprop;reflexivity). apply hset_decpaths. intros x y. destruct x,y; first [left;reflexivity|right;discriminate]. Defined.
Definition closed_cap_contract `{Univalence}:Contr (flag_realization (flag_subcomplex full_presentation closed_vertex)) := transport (fun T=>Contr (flag_realization T)) cells_chart cap_contract.
End MiddlePlus.

Module MiddleMinus.
Inductive V := v00 | v01 | v10 | v11 | v20 | v21 | e000 | e001 | e010 | e100 | e101 | e110 | e111 | e200 | e201 | e210 | e211 | f000 | f100 | f010 | f110 | f001 | f101 | f011 | f111.
Inductive E := a0001 | a0002 | a0011 | a0012 | a0101 | a0102 | a1000 | a1002 | a1010 | a1012 | a1100 | a1102 | a1110 | a1112 | a2000 | a2001 | a2010 | a2011 | a2100 | a2101 | a2110 | a2111 | b0000 | c0000 | b0001 | c0001 | b0002 | c0002 | b1000 | c1000 | b1001 | c1001 | b1002 | c1002 | b0100 | c0100 | b0101 | c0101 | b0102 | c0102 | b1100 | c1100 | b1101 | c1101 | b1102 | c1102 | b0010 | c0010 | b0011 | c0011 | b0012 | c0012 | b1010 | c1010 | b1011 | c1011 | b1012 | c1012 | c0110 | b0111 | c0111 | b0112 | c0112 | c1110 | b1111 | c1111 | b1112 | c1112.
Inductive F := t00001 | t00002 | t00010 | t00012 | t00020 | t00021 | t10001 | t10002 | t10010 | t10012 | t10020 | t10021 | t01001 | t01002 | t01010 | t01012 | t01020 | t01021 | t11001 | t11002 | t11010 | t11012 | t11020 | t11021 | t00101 | t00102 | t00110 | t00112 | t00120 | t00121 | t10101 | t10102 | t10110 | t10112 | t10120 | t10121 | t01110 | t01112 | t01120 | t01121 | t11110 | t11112 | t11120 | t11121.
Local Definition src (x:E):V := match x with
 | a0001=>v10
 | a0002=>v20
 | a0011=>v10
 | a0012=>v21
 | a0101=>v11
 | a0102=>v20
 | a1000=>v00
 | a1002=>v20
 | a1010=>v00
 | a1012=>v21
 | a1100=>v01
 | a1102=>v20
 | a1110=>v01
 | a1112=>v21
 | a2000=>v00
 | a2001=>v10
 | a2010=>v00
 | a2011=>v11
 | a2100=>v01
 | a2101=>v10
 | a2110=>v01
 | a2111=>v11
 | b0000=>e000
 | c0000=>v00
 | b0001=>e100
 | c0001=>v10
 | b0002=>e200
 | c0002=>v20
 | b1000=>e000
 | c1000=>v01
 | b1001=>e110
 | c1001=>v10
 | b1002=>e210
 | c1002=>v20
 | b0100=>e010
 | c0100=>v00
 | b0101=>e100
 | c0101=>v11
 | b0102=>e201
 | c0102=>v20
 | b1100=>e010
 | c1100=>v01
 | b1101=>e110
 | c1101=>v11
 | b1102=>e211
 | c1102=>v20
 | b0010=>e001
 | c0010=>v00
 | b0011=>e101
 | c0011=>v10
 | b0012=>e200
 | c0012=>v21
 | b1010=>e001
 | c1010=>v01
 | b1011=>e111
 | c1011=>v10
 | b1012=>e210
 | c1012=>v21
 | c0110=>v00
 | b0111=>e101
 | c0111=>v11
 | b0112=>e201
 | c0112=>v21
 | c1110=>v01
 | b1111=>e111
 | c1111=>v11
 | b1112=>e211
 | c1112=>v21
 end.
Local Definition tgt (x:E):V := match x with
 | a0001=>e000
 | a0002=>e000
 | a0011=>e001
 | a0012=>e001
 | a0101=>e010
 | a0102=>e010
 | a1000=>e100
 | a1002=>e100
 | a1010=>e101
 | a1012=>e101
 | a1100=>e110
 | a1102=>e110
 | a1110=>e111
 | a1112=>e111
 | a2000=>e200
 | a2001=>e200
 | a2010=>e201
 | a2011=>e201
 | a2100=>e210
 | a2101=>e210
 | a2110=>e211
 | a2111=>e211
 | b0000=>f000
 | c0000=>f000
 | b0001=>f000
 | c0001=>f000
 | b0002=>f000
 | c0002=>f000
 | b1000=>f100
 | c1000=>f100
 | b1001=>f100
 | c1001=>f100
 | b1002=>f100
 | c1002=>f100
 | b0100=>f010
 | c0100=>f010
 | b0101=>f010
 | c0101=>f010
 | b0102=>f010
 | c0102=>f010
 | b1100=>f110
 | c1100=>f110
 | b1101=>f110
 | c1101=>f110
 | b1102=>f110
 | c1102=>f110
 | b0010=>f001
 | c0010=>f001
 | b0011=>f001
 | c0011=>f001
 | b0012=>f001
 | c0012=>f001
 | b1010=>f101
 | c1010=>f101
 | b1011=>f101
 | c1011=>f101
 | b1012=>f101
 | c1012=>f101
 | c0110=>f011
 | b0111=>f011
 | c0111=>f011
 | b0112=>f011
 | c0112=>f011
 | c1110=>f111
 | b1111=>f111
 | c1111=>f111
 | b1112=>f111
 | c1112=>f111
 end.
Local Definition first (x:F):E := match x with
 | t00001=>a0001
 | t00002=>a0002
 | t00010=>a1000
 | t00012=>a1002
 | t00020=>a2000
 | t00021=>a2001
 | t10001=>a0001
 | t10002=>a0002
 | t10010=>a1100
 | t10012=>a1102
 | t10020=>a2100
 | t10021=>a2101
 | t01001=>a0101
 | t01002=>a0102
 | t01010=>a1000
 | t01012=>a1002
 | t01020=>a2010
 | t01021=>a2011
 | t11001=>a0101
 | t11002=>a0102
 | t11010=>a1100
 | t11012=>a1102
 | t11020=>a2110
 | t11021=>a2111
 | t00101=>a0011
 | t00102=>a0012
 | t00110=>a1010
 | t00112=>a1012
 | t00120=>a2000
 | t00121=>a2001
 | t10101=>a0011
 | t10102=>a0012
 | t10110=>a1110
 | t10112=>a1112
 | t10120=>a2100
 | t10121=>a2101
 | t01110=>a1010
 | t01112=>a1012
 | t01120=>a2010
 | t01121=>a2011
 | t11110=>a1110
 | t11112=>a1112
 | t11120=>a2110
 | t11121=>a2111
 end.
Local Definition last (x:F):E := match x with
 | t00001=>b0000
 | t00002=>b0000
 | t00010=>b0001
 | t00012=>b0001
 | t00020=>b0002
 | t00021=>b0002
 | t10001=>b1000
 | t10002=>b1000
 | t10010=>b1001
 | t10012=>b1001
 | t10020=>b1002
 | t10021=>b1002
 | t01001=>b0100
 | t01002=>b0100
 | t01010=>b0101
 | t01012=>b0101
 | t01020=>b0102
 | t01021=>b0102
 | t11001=>b1100
 | t11002=>b1100
 | t11010=>b1101
 | t11012=>b1101
 | t11020=>b1102
 | t11021=>b1102
 | t00101=>b0010
 | t00102=>b0010
 | t00110=>b0011
 | t00112=>b0011
 | t00120=>b0012
 | t00121=>b0012
 | t10101=>b1010
 | t10102=>b1010
 | t10110=>b1011
 | t10112=>b1011
 | t10120=>b1012
 | t10121=>b1012
 | t01110=>b0111
 | t01112=>b0111
 | t01120=>b0112
 | t01121=>b0112
 | t11110=>b1111
 | t11112=>b1111
 | t11120=>b1112
 | t11121=>b1112
 end.
Local Definition long (x:F):E := match x with
 | t00001=>c0001
 | t00002=>c0002
 | t00010=>c0000
 | t00012=>c0002
 | t00020=>c0000
 | t00021=>c0001
 | t10001=>c1001
 | t10002=>c1002
 | t10010=>c1000
 | t10012=>c1002
 | t10020=>c1000
 | t10021=>c1001
 | t01001=>c0101
 | t01002=>c0102
 | t01010=>c0100
 | t01012=>c0102
 | t01020=>c0100
 | t01021=>c0101
 | t11001=>c1101
 | t11002=>c1102
 | t11010=>c1100
 | t11012=>c1102
 | t11020=>c1100
 | t11021=>c1101
 | t00101=>c0011
 | t00102=>c0012
 | t00110=>c0010
 | t00112=>c0012
 | t00120=>c0010
 | t00121=>c0011
 | t10101=>c1011
 | t10102=>c1012
 | t10110=>c1010
 | t10112=>c1012
 | t10120=>c1010
 | t10121=>c1011
 | t01110=>c0110
 | t01112=>c0112
 | t01120=>c0110
 | t01121=>c0111
 | t11110=>c1110
 | t11112=>c1112
 | t11120=>c1110
 | t11121=>c1111
 end.
Local Definition cap:FlagPresentation.
Proof. refine (Build_FlagPresentation V E src tgt F first last long _ _ _); intros []; reflexivity. Defined.
Local Definition functionsV `{Funext} (P:V->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xv00:P v00) (xv01:P v01) (xv10:P v10) (xv11:P v11) (xv20:P v20) (xv21:P v21) (xe000:P e000) (xe001:P e001) (xe010:P e010) (xe100:P e100) (xe101:P e101) (xe110:P e110) (xe111:P e111) (xe200:P e200) (xe201:P e201) (xe210:P e210) (xe211:P e211) (xf000:P f000) (xf100:P f100) (xf010:P f010) (xf110:P f110) (xf001:P f001) (xf101:P f101) (xf011:P f011) (xf111:P f111), Q (fun i => match i as j return P j with
 | v00=>xv00
 | v01=>xv01
 | v10=>xv10
 | v11=>xv11
 | v20=>xv20
 | v21=>xv21
 | e000=>xe000
 | e001=>xe001
 | e010=>xe010
 | e100=>xe100
 | e101=>xe101
 | e110=>xe110
 | e111=>xe111
 | e200=>xe200
 | e201=>xe201
 | e210=>xe210
 | e211=>xe211
 | f000=>xf000
 | f100=>xf100
 | f010=>xf010
 | f110=>xf110
 | f001=>xf001
 | f101=>xf101
 | f011=>xf011
 | f111=>xf111
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f v00) (f v01) (f v10) (f v11) (f v20) (f v21) (f e000) (f e001) (f e010) (f e100) (f e101) (f e110) (f e111) (f e200) (f e201) (f e210) (f e211) (f f000) (f f100) (f f010) (f f110) (f f001) (f f101) (f f011) (f f111))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsE `{Funext} (P:E->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xa0001:P a0001) (xa0002:P a0002) (xa0011:P a0011) (xa0012:P a0012) (xa0101:P a0101) (xa0102:P a0102) (xa1000:P a1000) (xa1002:P a1002) (xa1010:P a1010) (xa1012:P a1012) (xa1100:P a1100) (xa1102:P a1102) (xa1110:P a1110) (xa1112:P a1112) (xa2000:P a2000) (xa2001:P a2001) (xa2010:P a2010) (xa2011:P a2011) (xa2100:P a2100) (xa2101:P a2101) (xa2110:P a2110) (xa2111:P a2111) (xb0000:P b0000) (xc0000:P c0000) (xb0001:P b0001) (xc0001:P c0001) (xb0002:P b0002) (xc0002:P c0002) (xb1000:P b1000) (xc1000:P c1000) (xb1001:P b1001) (xc1001:P c1001) (xb1002:P b1002) (xc1002:P c1002) (xb0100:P b0100) (xc0100:P c0100) (xb0101:P b0101) (xc0101:P c0101) (xb0102:P b0102) (xc0102:P c0102) (xb1100:P b1100) (xc1100:P c1100) (xb1101:P b1101) (xc1101:P c1101) (xb1102:P b1102) (xc1102:P c1102) (xb0010:P b0010) (xc0010:P c0010) (xb0011:P b0011) (xc0011:P c0011) (xb0012:P b0012) (xc0012:P c0012) (xb1010:P b1010) (xc1010:P c1010) (xb1011:P b1011) (xc1011:P c1011) (xb1012:P b1012) (xc1012:P c1012) (xc0110:P c0110) (xb0111:P b0111) (xc0111:P c0111) (xb0112:P b0112) (xc0112:P c0112) (xc1110:P c1110) (xb1111:P b1111) (xc1111:P c1111) (xb1112:P b1112) (xc1112:P c1112), Q (fun i => match i as j return P j with
 | a0001=>xa0001
 | a0002=>xa0002
 | a0011=>xa0011
 | a0012=>xa0012
 | a0101=>xa0101
 | a0102=>xa0102
 | a1000=>xa1000
 | a1002=>xa1002
 | a1010=>xa1010
 | a1012=>xa1012
 | a1100=>xa1100
 | a1102=>xa1102
 | a1110=>xa1110
 | a1112=>xa1112
 | a2000=>xa2000
 | a2001=>xa2001
 | a2010=>xa2010
 | a2011=>xa2011
 | a2100=>xa2100
 | a2101=>xa2101
 | a2110=>xa2110
 | a2111=>xa2111
 | b0000=>xb0000
 | c0000=>xc0000
 | b0001=>xb0001
 | c0001=>xc0001
 | b0002=>xb0002
 | c0002=>xc0002
 | b1000=>xb1000
 | c1000=>xc1000
 | b1001=>xb1001
 | c1001=>xc1001
 | b1002=>xb1002
 | c1002=>xc1002
 | b0100=>xb0100
 | c0100=>xc0100
 | b0101=>xb0101
 | c0101=>xc0101
 | b0102=>xb0102
 | c0102=>xc0102
 | b1100=>xb1100
 | c1100=>xc1100
 | b1101=>xb1101
 | c1101=>xc1101
 | b1102=>xb1102
 | c1102=>xc1102
 | b0010=>xb0010
 | c0010=>xc0010
 | b0011=>xb0011
 | c0011=>xc0011
 | b0012=>xb0012
 | c0012=>xc0012
 | b1010=>xb1010
 | c1010=>xc1010
 | b1011=>xb1011
 | c1011=>xc1011
 | b1012=>xb1012
 | c1012=>xc1012
 | c0110=>xc0110
 | b0111=>xb0111
 | c0111=>xc0111
 | b0112=>xb0112
 | c0112=>xc0112
 | c1110=>xc1110
 | b1111=>xb1111
 | c1111=>xc1111
 | b1112=>xb1112
 | c1112=>xc1112
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f a0001) (f a0002) (f a0011) (f a0012) (f a0101) (f a0102) (f a1000) (f a1002) (f a1010) (f a1012) (f a1100) (f a1102) (f a1110) (f a1112) (f a2000) (f a2001) (f a2010) (f a2011) (f a2100) (f a2101) (f a2110) (f a2111) (f b0000) (f c0000) (f b0001) (f c0001) (f b0002) (f c0002) (f b1000) (f c1000) (f b1001) (f c1001) (f b1002) (f c1002) (f b0100) (f c0100) (f b0101) (f c0101) (f b0102) (f c0102) (f b1100) (f c1100) (f b1101) (f c1101) (f b1102) (f c1102) (f b0010) (f c0010) (f b0011) (f c0011) (f b0012) (f c0012) (f b1010) (f c1010) (f b1011) (f c1011) (f b1012) (f c1012) (f c0110) (f b0111) (f c0111) (f b0112) (f c0112) (f c1110) (f b1111) (f c1111) (f b1112) (f c1112))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsF `{Funext} (P:F->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xt00001:P t00001) (xt00002:P t00002) (xt00010:P t00010) (xt00012:P t00012) (xt00020:P t00020) (xt00021:P t00021) (xt10001:P t10001) (xt10002:P t10002) (xt10010:P t10010) (xt10012:P t10012) (xt10020:P t10020) (xt10021:P t10021) (xt01001:P t01001) (xt01002:P t01002) (xt01010:P t01010) (xt01012:P t01012) (xt01020:P t01020) (xt01021:P t01021) (xt11001:P t11001) (xt11002:P t11002) (xt11010:P t11010) (xt11012:P t11012) (xt11020:P t11020) (xt11021:P t11021) (xt00101:P t00101) (xt00102:P t00102) (xt00110:P t00110) (xt00112:P t00112) (xt00120:P t00120) (xt00121:P t00121) (xt10101:P t10101) (xt10102:P t10102) (xt10110:P t10110) (xt10112:P t10112) (xt10120:P t10120) (xt10121:P t10121) (xt01110:P t01110) (xt01112:P t01112) (xt01120:P t01120) (xt01121:P t01121) (xt11110:P t11110) (xt11112:P t11112) (xt11120:P t11120) (xt11121:P t11121), Q (fun i => match i as j return P j with
 | t00001=>xt00001
 | t00002=>xt00002
 | t00010=>xt00010
 | t00012=>xt00012
 | t00020=>xt00020
 | t00021=>xt00021
 | t10001=>xt10001
 | t10002=>xt10002
 | t10010=>xt10010
 | t10012=>xt10012
 | t10020=>xt10020
 | t10021=>xt10021
 | t01001=>xt01001
 | t01002=>xt01002
 | t01010=>xt01010
 | t01012=>xt01012
 | t01020=>xt01020
 | t01021=>xt01021
 | t11001=>xt11001
 | t11002=>xt11002
 | t11010=>xt11010
 | t11012=>xt11012
 | t11020=>xt11020
 | t11021=>xt11021
 | t00101=>xt00101
 | t00102=>xt00102
 | t00110=>xt00110
 | t00112=>xt00112
 | t00120=>xt00120
 | t00121=>xt00121
 | t10101=>xt10101
 | t10102=>xt10102
 | t10110=>xt10110
 | t10112=>xt10112
 | t10120=>xt10120
 | t10121=>xt10121
 | t01110=>xt01110
 | t01112=>xt01112
 | t01120=>xt01120
 | t01121=>xt01121
 | t11110=>xt11110
 | t11112=>xt11112
 | t11120=>xt11120
 | t11121=>xt11121
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f t00001) (f t00002) (f t00010) (f t00012) (f t00020) (f t00021) (f t10001) (f t10002) (f t10010) (f t10012) (f t10020) (f t10021) (f t01001) (f t01002) (f t01010) (f t01012) (f t01020) (f t01021) (f t11001) (f t11002) (f t11010) (f t11012) (f t11020) (f t11021) (f t00101) (f t00102) (f t00110) (f t00112) (f t00120) (f t00121) (f t10101) (f t10102) (f t10110) (f t10112) (f t10120) (f t10121) (f t01110) (f t01112) (f t01120) (f t01121) (f t11110) (f t11112) (f t11120) (f t11121))). apply path_forall. intros []; reflexivity. Defined.
Local Definition point_labels {Y:Type}(y:Y): flag_cells cap Y.
Proof. exists (fun i=>match i return Y with | v00=>y | v01=>y | v10=>y | v11=>y | v20=>y | v21=>y | e000=>y | e001=>y | e010=>y | e100=>y | e101=>y | e110=>y | e111=>y | e200=>y | e201=>y | e210=>y | e211=>y | f000=>y | f100=>y | f010=>y | f110=>y | f001=>y | f101=>y | f011=>y | f111=>y end). unshelve eexists; intros []; reflexivity. Defined.
Local Definition labels_contract `{Funext} (Y:Type)(c:flag_cells cap Y):c=point_labels (c.1 v00).
Proof. destruct c as [v [e t]]. revert t. revert e. revert v.
 snapply functionsV. intros xv00 xv01 xv10 xv11 xv20 xv21 xe000 xe001 xe010 xe100 xe101 xe110 xe111 xe200 xe201 xe210 xe211 xf000 xf100 xf010 xf110 xf001 xf101 xf011 xf111.
 snapply functionsE. intros pa0001 pa0002 pa0011 pa0012 pa0101 pa0102 pa1000 pa1002 pa1010 pa1012 pa1100 pa1102 pa1110 pa1112 pa2000 pa2001 pa2010 pa2011 pa2100 pa2101 pa2110 pa2111 pb0000 pc0000 pb0001 pc0001 pb0002 pc0002 pb1000 pc1000 pb1001 pc1001 pb1002 pc1002 pb0100 pc0100 pb0101 pc0101 pb0102 pc0102 pb1100 pc1100 pb1101 pc1101 pb1102 pc1102 pb0010 pc0010 pb0011 pc0011 pb0012 pc0012 pb1010 pc1010 pb1011 pc1011 pb1012 pc1012 pc0110 pb0111 pc0111 pb0112 pc0112 pc1110 pb1111 pc1111 pb1112 pc1112.
 snapply functionsF. intros qt00001 qt00002 qt00010 qt00012 qt00020 qt00021 qt10001 qt10002 qt10010 qt10012 qt10020 qt10021 qt01001 qt01002 qt01010 qt01012 qt01020 qt01021 qt11001 qt11002 qt11010 qt11012 qt11020 qt11021 qt00101 qt00102 qt00110 qt00112 qt00120 qt00121 qt10101 qt10102 qt10110 qt10112 qt10120 qt10121 qt01110 qt01112 qt01120 qt01121 qt11110 qt11112 qt11120 qt11121.
 change (xv10=xe000) in pa0001.
 change (xv20=xe000) in pa0002.
 change (xv10=xe001) in pa0011.
 change (xv21=xe001) in pa0012.
 change (xv11=xe010) in pa0101.
 change (xv20=xe010) in pa0102.
 change (xv00=xe100) in pa1000.
 change (xv20=xe100) in pa1002.
 change (xv00=xe101) in pa1010.
 change (xv21=xe101) in pa1012.
 change (xv01=xe110) in pa1100.
 change (xv20=xe110) in pa1102.
 change (xv01=xe111) in pa1110.
 change (xv21=xe111) in pa1112.
 change (xv00=xe200) in pa2000.
 change (xv10=xe200) in pa2001.
 change (xv00=xe201) in pa2010.
 change (xv11=xe201) in pa2011.
 change (xv01=xe210) in pa2100.
 change (xv10=xe210) in pa2101.
 change (xv01=xe211) in pa2110.
 change (xv11=xe211) in pa2111.
 change (xe000=xf000) in pb0000.
 change (xv00=xf000) in pc0000.
 change (xe100=xf000) in pb0001.
 change (xv10=xf000) in pc0001.
 change (xe200=xf000) in pb0002.
 change (xv20=xf000) in pc0002.
 change (xe000=xf100) in pb1000.
 change (xv01=xf100) in pc1000.
 change (xe110=xf100) in pb1001.
 change (xv10=xf100) in pc1001.
 change (xe210=xf100) in pb1002.
 change (xv20=xf100) in pc1002.
 change (xe010=xf010) in pb0100.
 change (xv00=xf010) in pc0100.
 change (xe100=xf010) in pb0101.
 change (xv11=xf010) in pc0101.
 change (xe201=xf010) in pb0102.
 change (xv20=xf010) in pc0102.
 change (xe010=xf110) in pb1100.
 change (xv01=xf110) in pc1100.
 change (xe110=xf110) in pb1101.
 change (xv11=xf110) in pc1101.
 change (xe211=xf110) in pb1102.
 change (xv20=xf110) in pc1102.
 change (xe001=xf001) in pb0010.
 change (xv00=xf001) in pc0010.
 change (xe101=xf001) in pb0011.
 change (xv10=xf001) in pc0011.
 change (xe200=xf001) in pb0012.
 change (xv21=xf001) in pc0012.
 change (xe001=xf101) in pb1010.
 change (xv01=xf101) in pc1010.
 change (xe111=xf101) in pb1011.
 change (xv10=xf101) in pc1011.
 change (xe210=xf101) in pb1012.
 change (xv21=xf101) in pc1012.
 change (xv00=xf011) in pc0110.
 change (xe101=xf011) in pb0111.
 change (xv11=xf011) in pc0111.
 change (xe201=xf011) in pb0112.
 change (xv21=xf011) in pc0112.
 change (xv01=xf111) in pc1110.
 change (xe111=xf111) in pb1111.
 change (xv11=xf111) in pc1111.
 change (xe211=xf111) in pb1112.
 change (xv21=xf111) in pc1112.
 change (FlagCells.triangle_relation pa0001 pb0000 pc0001) in qt00001.
 change (FlagCells.triangle_relation pa0002 pb0000 pc0002) in qt00002.
 change (FlagCells.triangle_relation pa1000 pb0001 pc0000) in qt00010.
 change (FlagCells.triangle_relation pa1002 pb0001 pc0002) in qt00012.
 change (FlagCells.triangle_relation pa2000 pb0002 pc0000) in qt00020.
 change (FlagCells.triangle_relation pa2001 pb0002 pc0001) in qt00021.
 change (FlagCells.triangle_relation pa0001 pb1000 pc1001) in qt10001.
 change (FlagCells.triangle_relation pa0002 pb1000 pc1002) in qt10002.
 change (FlagCells.triangle_relation pa1100 pb1001 pc1000) in qt10010.
 change (FlagCells.triangle_relation pa1102 pb1001 pc1002) in qt10012.
 change (FlagCells.triangle_relation pa2100 pb1002 pc1000) in qt10020.
 change (FlagCells.triangle_relation pa2101 pb1002 pc1001) in qt10021.
 change (FlagCells.triangle_relation pa0101 pb0100 pc0101) in qt01001.
 change (FlagCells.triangle_relation pa0102 pb0100 pc0102) in qt01002.
 change (FlagCells.triangle_relation pa1000 pb0101 pc0100) in qt01010.
 change (FlagCells.triangle_relation pa1002 pb0101 pc0102) in qt01012.
 change (FlagCells.triangle_relation pa2010 pb0102 pc0100) in qt01020.
 change (FlagCells.triangle_relation pa2011 pb0102 pc0101) in qt01021.
 change (FlagCells.triangle_relation pa0101 pb1100 pc1101) in qt11001.
 change (FlagCells.triangle_relation pa0102 pb1100 pc1102) in qt11002.
 change (FlagCells.triangle_relation pa1100 pb1101 pc1100) in qt11010.
 change (FlagCells.triangle_relation pa1102 pb1101 pc1102) in qt11012.
 change (FlagCells.triangle_relation pa2110 pb1102 pc1100) in qt11020.
 change (FlagCells.triangle_relation pa2111 pb1102 pc1101) in qt11021.
 change (FlagCells.triangle_relation pa0011 pb0010 pc0011) in qt00101.
 change (FlagCells.triangle_relation pa0012 pb0010 pc0012) in qt00102.
 change (FlagCells.triangle_relation pa1010 pb0011 pc0010) in qt00110.
 change (FlagCells.triangle_relation pa1012 pb0011 pc0012) in qt00112.
 change (FlagCells.triangle_relation pa2000 pb0012 pc0010) in qt00120.
 change (FlagCells.triangle_relation pa2001 pb0012 pc0011) in qt00121.
 change (FlagCells.triangle_relation pa0011 pb1010 pc1011) in qt10101.
 change (FlagCells.triangle_relation pa0012 pb1010 pc1012) in qt10102.
 change (FlagCells.triangle_relation pa1110 pb1011 pc1010) in qt10110.
 change (FlagCells.triangle_relation pa1112 pb1011 pc1012) in qt10112.
 change (FlagCells.triangle_relation pa2100 pb1012 pc1010) in qt10120.
 change (FlagCells.triangle_relation pa2101 pb1012 pc1011) in qt10121.
 change (FlagCells.triangle_relation pa1010 pb0111 pc0110) in qt01110.
 change (FlagCells.triangle_relation pa1012 pb0111 pc0112) in qt01112.
 change (FlagCells.triangle_relation pa2010 pb0112 pc0110) in qt01120.
 change (FlagCells.triangle_relation pa2011 pb0112 pc0111) in qt01121.
 change (FlagCells.triangle_relation pa1110 pb1111 pc1110) in qt11110.
 change (FlagCells.triangle_relation pa1112 pb1111 pc1112) in qt11112.
 change (FlagCells.triangle_relation pa2110 pb1112 pc1110) in qt11120.
 change (FlagCells.triangle_relation pa2111 pb1112 pc1111) in qt11121.
 destruct pa1000.
 destruct pa1002.
 destruct pa0002.
 destruct pa0001.
 destruct pa0011.
 destruct pa0012.
 destruct pa0102.
 destruct pa0101.
 destruct pa1010.
 destruct pa1102.
 destruct pa1100.
 destruct pa1110.
 destruct pa2000.
 destruct pa2010.
 destruct pa2100.
 destruct pa2110.
 destruct pb0000.
 destruct pb1000.
 destruct pb0100.
 destruct pb1100.
 destruct pb0010.
 destruct pb1010.
 destruct pc0110.
 destruct pc1110.
 move qt00001 before pc0001. revert dependent pc0001. snapply (erase_triangle_edge (inr tt)). intro qt00021.
 move qt00002 before pc0002. revert dependent pc0002. snapply (erase_triangle_edge (inr tt)). intro qt00012.
 move qt00012 before pb0001. revert dependent pb0001. snapply (erase_triangle_edge (inl false)). intro qt00010.
 move qt00010 before pc0000. revert dependent pc0000. snapply (erase_triangle_edge (inr tt)). intro qt00020.
 move qt00020 before pb0002. revert dependent pb0002. snapply (erase_triangle_edge (inl false)). intro qt00021.
 move qt00021 before pa2001. revert dependent pa2001. snapply (erase_triangle_edge (inl true)). intro qt00121.
 move qt10001 before pc1001. revert dependent pc1001. snapply (erase_triangle_edge (inr tt)). intro qt10021.
 move qt10002 before pc1002. revert dependent pc1002. snapply (erase_triangle_edge (inr tt)). intro qt10012.
 move qt10012 before pb1001. revert dependent pb1001. snapply (erase_triangle_edge (inl false)). intro qt10010.
 move qt10010 before pc1000. revert dependent pc1000. snapply (erase_triangle_edge (inr tt)). intro qt10020.
 move qt10020 before pb1002. revert dependent pb1002. snapply (erase_triangle_edge (inl false)). intro qt10021.
 move qt10021 before pa2101. revert dependent pa2101. snapply (erase_triangle_edge (inl true)). intro qt10121.
 move qt01001 before pc0101. revert dependent pc0101. snapply (erase_triangle_edge (inr tt)). intro qt01021.
 move qt01002 before pc0102. revert dependent pc0102. snapply (erase_triangle_edge (inr tt)). intro qt01012.
 move qt01012 before pb0101. revert dependent pb0101. snapply (erase_triangle_edge (inl false)). intro qt01010.
 move qt01010 before pc0100. revert dependent pc0100. snapply (erase_triangle_edge (inr tt)). intro qt01020.
 move qt01020 before pb0102. revert dependent pb0102. snapply (erase_triangle_edge (inl false)). intro qt01021.
 move qt01021 before pa2011. revert dependent pa2011. snapply (erase_triangle_edge (inl true)). intro qt01121.
 move qt11001 before pc1101. revert dependent pc1101. snapply (erase_triangle_edge (inr tt)). intro qt11021.
 move qt11002 before pc1102. revert dependent pc1102. snapply (erase_triangle_edge (inr tt)). intro qt11012.
 move qt11012 before pb1101. revert dependent pb1101. snapply (erase_triangle_edge (inl false)). intro qt11010.
 move qt11010 before pc1100. revert dependent pc1100. snapply (erase_triangle_edge (inr tt)). intro qt11020.
 move qt11020 before pb1102. revert dependent pb1102. snapply (erase_triangle_edge (inl false)). intro qt11021.
 move qt11021 before pa2111. revert dependent pa2111. snapply (erase_triangle_edge (inl true)). intro qt11121.
 move qt00101 before pc0011. revert dependent pc0011. snapply (erase_triangle_edge (inr tt)). intro qt00121.
 move qt00102 before pc0012. revert dependent pc0012. snapply (erase_triangle_edge (inr tt)). intro qt00112.
 move qt00121 before pb0012. revert dependent pb0012. snapply (erase_triangle_edge (inl false)). intro qt00120.
 move qt00120 before pc0010. revert dependent pc0010. snapply (erase_triangle_edge (inr tt)). intro qt00110.
 move qt00110 before pb0011. revert dependent pb0011. snapply (erase_triangle_edge (inl false)). intro qt00112.
 move qt00112 before pa1012. revert dependent pa1012. snapply (erase_triangle_edge (inl true)). intro qt01112.
 move qt10101 before pc1011. revert dependent pc1011. snapply (erase_triangle_edge (inr tt)). intro qt10121.
 move qt10102 before pc1012. revert dependent pc1012. snapply (erase_triangle_edge (inr tt)). intro qt10112.
 move qt10121 before pb1012. revert dependent pb1012. snapply (erase_triangle_edge (inl false)). intro qt10120.
 move qt10120 before pc1010. revert dependent pc1010. snapply (erase_triangle_edge (inr tt)). intro qt10110.
 move qt10110 before pb1011. revert dependent pb1011. snapply (erase_triangle_edge (inl false)). intro qt10112.
 move qt10112 before pa1112. revert dependent pa1112. snapply (erase_triangle_edge (inl true)). intro qt11112.
 move qt01110 before pb0111. revert dependent pb0111. snapply (erase_triangle_edge (inl false)). intro qt01112.
 move qt01112 before pc0112. revert dependent pc0112. snapply (erase_triangle_edge (inr tt)).
 move qt01120 before pb0112. revert dependent pb0112. snapply (erase_triangle_edge (inl false)). intro qt01121.
 move qt01121 before pc0111. revert dependent pc0111. snapply (erase_triangle_edge (inr tt)).
 move qt11110 before pb1111. revert dependent pb1111. snapply (erase_triangle_edge (inl false)). intro qt11112.
 move qt11112 before pc1112. revert dependent pc1112. snapply (erase_triangle_edge (inr tt)).
 move qt11120 before pb1112. revert dependent pb1112. snapply (erase_triangle_edge (inl false)). intro qt11121.
 move qt11121 before pc1111. revert dependent pc1111. snapply (erase_triangle_edge (inr tt)).
 reflexivity. Qed.
Local Definition cap_contract `{Funext}:Contr (flag_realization cap).
Proof. pose (root:=@pushl _ _ _ (FlagCells.boundary_loop cap) (@fst F Circle) (coeq v00)). refine (Build_Contr _ root _). assert (p:const root=idmap). { apply (equiv_inj (flag_cells_equiv cap _)). exact (labels_contract _ (flag_cells_equiv cap _ (const root)) @ (labels_contract _ (flag_cells_equiv cap _ idmap))^). } exact (ap10 p). Qed.
Definition closed_vertex (v:UnitVertex):Bool := match v with
 | V_v00=>true
 | V_v01=>true
 | V_v10=>true
 | V_v11=>true
 | V_v20=>true
 | V_v21=>true
 | V_e000=>true
 | V_e001=>true
 | V_e010=>true
 | V_e011=>false
 | V_e100=>true
 | V_e101=>true
 | V_e110=>true
 | V_e111=>true
 | V_e200=>true
 | V_e201=>true
 | V_e210=>true
 | V_e211=>true
 | V_f000=>true
 | V_f100=>true
 | V_f010=>true
 | V_f110=>true
 | V_f001=>true
 | V_f101=>true
 | V_f011=>true
 | V_f111=>true
 end.
Local Definition P:=flag_subcomplex full_presentation closed_vertex.
Local Definition includeV (x:V):flag_vertex P.
Proof. destruct x.
 - exists (V_v00). reflexivity.
 - exists (V_v01). reflexivity.
 - exists (V_v10). reflexivity.
 - exists (V_v11). reflexivity.
 - exists (V_v20). reflexivity.
 - exists (V_v21). reflexivity.
 - exists (V_e000). reflexivity.
 - exists (V_e001). reflexivity.
 - exists (V_e010). reflexivity.
 - exists (V_e100). reflexivity.
 - exists (V_e101). reflexivity.
 - exists (V_e110). reflexivity.
 - exists (V_e111). reflexivity.
 - exists (V_e200). reflexivity.
 - exists (V_e201). reflexivity.
 - exists (V_e210). reflexivity.
 - exists (V_e211). reflexivity.
 - exists (V_f000). reflexivity.
 - exists (V_f100). reflexivity.
 - exists (V_f010). reflexivity.
 - exists (V_f110). reflexivity.
 - exists (V_f001). reflexivity.
 - exists (V_f101). reflexivity.
 - exists (V_f011). reflexivity.
 - exists (V_f111). reflexivity.
Defined.
Local Definition selectV (x:flag_vertex P):V.
Proof. destruct x as [x p]. destruct x.
 - exact v00.
 - exact v01.
 - exact v10.
 - exact v11.
 - exact v20.
 - exact v21.
 - exact e000.
 - exact e001.
 - exact e010.
 - first [discriminate p].
 - exact e100.
 - exact e101.
 - exact e110.
 - exact e111.
 - exact e200.
 - exact e201.
 - exact e210.
 - exact e211.
 - exact f000.
 - exact f100.
 - exact f010.
 - exact f110.
 - exact f001.
 - exact f101.
 - exact f011.
 - exact f111.
Defined.
Local Definition enumV : V<~>flag_vertex P.
Proof. refine (equiv_adjointify includeV selectV _ _).
 - intros [x p]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p ].
 - intros []; reflexivity. Defined.
Local Definition includeE (x:E):flag_edge P.
Proof. destruct x.
 - exists (E_a0001). split; reflexivity.
 - exists (E_a0002). split; reflexivity.
 - exists (E_a0011). split; reflexivity.
 - exists (E_a0012). split; reflexivity.
 - exists (E_a0101). split; reflexivity.
 - exists (E_a0102). split; reflexivity.
 - exists (E_a1000). split; reflexivity.
 - exists (E_a1002). split; reflexivity.
 - exists (E_a1010). split; reflexivity.
 - exists (E_a1012). split; reflexivity.
 - exists (E_a1100). split; reflexivity.
 - exists (E_a1102). split; reflexivity.
 - exists (E_a1110). split; reflexivity.
 - exists (E_a1112). split; reflexivity.
 - exists (E_a2000). split; reflexivity.
 - exists (E_a2001). split; reflexivity.
 - exists (E_a2010). split; reflexivity.
 - exists (E_a2011). split; reflexivity.
 - exists (E_a2100). split; reflexivity.
 - exists (E_a2101). split; reflexivity.
 - exists (E_a2110). split; reflexivity.
 - exists (E_a2111). split; reflexivity.
 - exists (E_b0000). split; reflexivity.
 - exists (E_c0000). split; reflexivity.
 - exists (E_b0001). split; reflexivity.
 - exists (E_c0001). split; reflexivity.
 - exists (E_b0002). split; reflexivity.
 - exists (E_c0002). split; reflexivity.
 - exists (E_b1000). split; reflexivity.
 - exists (E_c1000). split; reflexivity.
 - exists (E_b1001). split; reflexivity.
 - exists (E_c1001). split; reflexivity.
 - exists (E_b1002). split; reflexivity.
 - exists (E_c1002). split; reflexivity.
 - exists (E_b0100). split; reflexivity.
 - exists (E_c0100). split; reflexivity.
 - exists (E_b0101). split; reflexivity.
 - exists (E_c0101). split; reflexivity.
 - exists (E_b0102). split; reflexivity.
 - exists (E_c0102). split; reflexivity.
 - exists (E_b1100). split; reflexivity.
 - exists (E_c1100). split; reflexivity.
 - exists (E_b1101). split; reflexivity.
 - exists (E_c1101). split; reflexivity.
 - exists (E_b1102). split; reflexivity.
 - exists (E_c1102). split; reflexivity.
 - exists (E_b0010). split; reflexivity.
 - exists (E_c0010). split; reflexivity.
 - exists (E_b0011). split; reflexivity.
 - exists (E_c0011). split; reflexivity.
 - exists (E_b0012). split; reflexivity.
 - exists (E_c0012). split; reflexivity.
 - exists (E_b1010). split; reflexivity.
 - exists (E_c1010). split; reflexivity.
 - exists (E_b1011). split; reflexivity.
 - exists (E_c1011). split; reflexivity.
 - exists (E_b1012). split; reflexivity.
 - exists (E_c1012). split; reflexivity.
 - exists (E_c0110). split; reflexivity.
 - exists (E_b0111). split; reflexivity.
 - exists (E_c0111). split; reflexivity.
 - exists (E_b0112). split; reflexivity.
 - exists (E_c0112). split; reflexivity.
 - exists (E_c1110). split; reflexivity.
 - exists (E_b1111). split; reflexivity.
 - exists (E_c1111). split; reflexivity.
 - exists (E_b1112). split; reflexivity.
 - exists (E_c1112). split; reflexivity.
Defined.
Local Definition selectE (x:flag_edge P):E.
Proof. destruct x as [x [p q]]. destruct x.
 - exact a0001.
 - exact a0002.
 - exact a0011.
 - exact a0012.
 - exact a0101.
 - exact a0102.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact a1000.
 - exact a1002.
 - exact a1010.
 - exact a1012.
 - exact a1100.
 - exact a1102.
 - exact a1110.
 - exact a1112.
 - exact a2000.
 - exact a2001.
 - exact a2010.
 - exact a2011.
 - exact a2100.
 - exact a2101.
 - exact a2110.
 - exact a2111.
 - exact b0000.
 - exact c0000.
 - exact b0001.
 - exact c0001.
 - exact b0002.
 - exact c0002.
 - exact b1000.
 - exact c1000.
 - exact b1001.
 - exact c1001.
 - exact b1002.
 - exact c1002.
 - exact b0100.
 - exact c0100.
 - exact b0101.
 - exact c0101.
 - exact b0102.
 - exact c0102.
 - exact b1100.
 - exact c1100.
 - exact b1101.
 - exact c1101.
 - exact b1102.
 - exact c1102.
 - exact b0010.
 - exact c0010.
 - exact b0011.
 - exact c0011.
 - exact b0012.
 - exact c0012.
 - exact b1010.
 - exact c1010.
 - exact b1011.
 - exact c1011.
 - exact b1012.
 - exact c1012.
 - first [discriminate p|discriminate q].
 - exact c0110.
 - exact b0111.
 - exact c0111.
 - exact b0112.
 - exact c0112.
 - first [discriminate p|discriminate q].
 - exact c1110.
 - exact b1111.
 - exact c1111.
 - exact b1112.
 - exact c1112.
Defined.
Local Definition enumE : E<~>flag_edge P.
Proof. refine (equiv_adjointify includeE selectE _ _).
 - intros [x [p q]]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q ].
 - intros []; reflexivity. Defined.
Local Definition includeF (x:F):flag_triangle P.
Proof. destruct x.
 - exists (inr tt). repeat split; reflexivity.
 - exists (inl F_t00002). repeat split; reflexivity.
 - exists (inl F_t00010). repeat split; reflexivity.
 - exists (inl F_t00012). repeat split; reflexivity.
 - exists (inl F_t00020). repeat split; reflexivity.
 - exists (inl F_t00021). repeat split; reflexivity.
 - exists (inl F_t10001). repeat split; reflexivity.
 - exists (inl F_t10002). repeat split; reflexivity.
 - exists (inl F_t10010). repeat split; reflexivity.
 - exists (inl F_t10012). repeat split; reflexivity.
 - exists (inl F_t10020). repeat split; reflexivity.
 - exists (inl F_t10021). repeat split; reflexivity.
 - exists (inl F_t01001). repeat split; reflexivity.
 - exists (inl F_t01002). repeat split; reflexivity.
 - exists (inl F_t01010). repeat split; reflexivity.
 - exists (inl F_t01012). repeat split; reflexivity.
 - exists (inl F_t01020). repeat split; reflexivity.
 - exists (inl F_t01021). repeat split; reflexivity.
 - exists (inl F_t11001). repeat split; reflexivity.
 - exists (inl F_t11002). repeat split; reflexivity.
 - exists (inl F_t11010). repeat split; reflexivity.
 - exists (inl F_t11012). repeat split; reflexivity.
 - exists (inl F_t11020). repeat split; reflexivity.
 - exists (inl F_t11021). repeat split; reflexivity.
 - exists (inl F_t00101). repeat split; reflexivity.
 - exists (inl F_t00102). repeat split; reflexivity.
 - exists (inl F_t00110). repeat split; reflexivity.
 - exists (inl F_t00112). repeat split; reflexivity.
 - exists (inl F_t00120). repeat split; reflexivity.
 - exists (inl F_t00121). repeat split; reflexivity.
 - exists (inl F_t10101). repeat split; reflexivity.
 - exists (inl F_t10102). repeat split; reflexivity.
 - exists (inl F_t10110). repeat split; reflexivity.
 - exists (inl F_t10112). repeat split; reflexivity.
 - exists (inl F_t10120). repeat split; reflexivity.
 - exists (inl F_t10121). repeat split; reflexivity.
 - exists (inl F_t01110). repeat split; reflexivity.
 - exists (inl F_t01112). repeat split; reflexivity.
 - exists (inl F_t01120). repeat split; reflexivity.
 - exists (inl F_t01121). repeat split; reflexivity.
 - exists (inl F_t11110). repeat split; reflexivity.
 - exists (inl F_t11112). repeat split; reflexivity.
 - exists (inl F_t11120). repeat split; reflexivity.
 - exists (inl F_t11121). repeat split; reflexivity.
Defined.
Local Definition selectF (x:flag_triangle P):F.
Proof. destruct x as [x [p [q u]]]. destruct x as [[]|[]].
 - exact t00002.
 - exact t00010.
 - exact t00012.
 - exact t00020.
 - exact t00021.
 - exact t10001.
 - exact t10002.
 - exact t10010.
 - exact t10012.
 - exact t10020.
 - exact t10021.
 - exact t01001.
 - exact t01002.
 - exact t01010.
 - exact t01012.
 - exact t01020.
 - exact t01021.
 - exact t11001.
 - exact t11002.
 - exact t11010.
 - exact t11012.
 - exact t11020.
 - exact t11021.
 - exact t00101.
 - exact t00102.
 - exact t00110.
 - exact t00112.
 - exact t00120.
 - exact t00121.
 - exact t10101.
 - exact t10102.
 - exact t10110.
 - exact t10112.
 - exact t10120.
 - exact t10121.
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t01110.
 - exact t01112.
 - exact t01120.
 - exact t01121.
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11110.
 - exact t11112.
 - exact t11120.
 - exact t11121.
 - exact t00001.
Defined.
Local Definition enumF : F<~>flag_triangle P.
Proof. refine (equiv_adjointify includeF selectF _ _).
 - intros [x [p [q u]]]. destruct x as [[]|[]]; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q | discriminate u].
 - intros []; reflexivity. Defined.
Local Definition cells_chart `{Univalence}:cap=P.
Proof. refine (SignedFlags.presentation_path cap P enumV enumE enumF _ _ _ _ _ _).1. all:try (intros [];apply path_sigma_hprop;reflexivity). apply hset_decpaths. intros x y. destruct x,y; first [left;reflexivity|right;discriminate]. Defined.
Definition closed_cap_contract `{Univalence}:Contr (flag_realization (flag_subcomplex full_presentation closed_vertex)) := transport (fun T=>Contr (flag_realization T)) cells_chart cap_contract.
End MiddleMinus.

Module FacePlus.
Inductive V := v01 | v11 | v21 | e011 | e111 | e211 | f111.
Inductive E := a0111 | a0112 | a1110 | a1112 | a2110 | a2111 | b1110 | c1110 | b1111 | c1111 | b1112 | c1112.
Inductive F := t11101 | t11102 | t11110 | t11112 | t11120 | t11121.
Local Definition src (x:E):V := match x with
 | a0111=>v11
 | a0112=>v21
 | a1110=>v01
 | a1112=>v21
 | a2110=>v01
 | a2111=>v11
 | b1110=>e011
 | c1110=>v01
 | b1111=>e111
 | c1111=>v11
 | b1112=>e211
 | c1112=>v21
 end.
Local Definition tgt (x:E):V := match x with
 | a0111=>e011
 | a0112=>e011
 | a1110=>e111
 | a1112=>e111
 | a2110=>e211
 | a2111=>e211
 | b1110=>f111
 | c1110=>f111
 | b1111=>f111
 | c1111=>f111
 | b1112=>f111
 | c1112=>f111
 end.
Local Definition first (x:F):E := match x with
 | t11101=>a0111
 | t11102=>a0112
 | t11110=>a1110
 | t11112=>a1112
 | t11120=>a2110
 | t11121=>a2111
 end.
Local Definition last (x:F):E := match x with
 | t11101=>b1110
 | t11102=>b1110
 | t11110=>b1111
 | t11112=>b1111
 | t11120=>b1112
 | t11121=>b1112
 end.
Local Definition long (x:F):E := match x with
 | t11101=>c1111
 | t11102=>c1112
 | t11110=>c1110
 | t11112=>c1112
 | t11120=>c1110
 | t11121=>c1111
 end.
Local Definition cap:FlagPresentation.
Proof. refine (Build_FlagPresentation V E src tgt F first last long _ _ _); intros []; reflexivity. Defined.
Local Definition functionsV `{Funext} (P:V->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xv01:P v01) (xv11:P v11) (xv21:P v21) (xe011:P e011) (xe111:P e111) (xe211:P e211) (xf111:P f111), Q (fun i => match i as j return P j with
 | v01=>xv01
 | v11=>xv11
 | v21=>xv21
 | e011=>xe011
 | e111=>xe111
 | e211=>xe211
 | f111=>xf111
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f v01) (f v11) (f v21) (f e011) (f e111) (f e211) (f f111))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsE `{Funext} (P:E->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xa0111:P a0111) (xa0112:P a0112) (xa1110:P a1110) (xa1112:P a1112) (xa2110:P a2110) (xa2111:P a2111) (xb1110:P b1110) (xc1110:P c1110) (xb1111:P b1111) (xc1111:P c1111) (xb1112:P b1112) (xc1112:P c1112), Q (fun i => match i as j return P j with
 | a0111=>xa0111
 | a0112=>xa0112
 | a1110=>xa1110
 | a1112=>xa1112
 | a2110=>xa2110
 | a2111=>xa2111
 | b1110=>xb1110
 | c1110=>xc1110
 | b1111=>xb1111
 | c1111=>xc1111
 | b1112=>xb1112
 | c1112=>xc1112
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f a0111) (f a0112) (f a1110) (f a1112) (f a2110) (f a2111) (f b1110) (f c1110) (f b1111) (f c1111) (f b1112) (f c1112))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsF `{Funext} (P:F->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xt11101:P t11101) (xt11102:P t11102) (xt11110:P t11110) (xt11112:P t11112) (xt11120:P t11120) (xt11121:P t11121), Q (fun i => match i as j return P j with
 | t11101=>xt11101
 | t11102=>xt11102
 | t11110=>xt11110
 | t11112=>xt11112
 | t11120=>xt11120
 | t11121=>xt11121
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f t11101) (f t11102) (f t11110) (f t11112) (f t11120) (f t11121))). apply path_forall. intros []; reflexivity. Defined.
Local Definition point_labels {Y:Type}(y:Y): flag_cells cap Y.
Proof. exists (fun i=>match i return Y with | v01=>y | v11=>y | v21=>y | e011=>y | e111=>y | e211=>y | f111=>y end). unshelve eexists; intros []; reflexivity. Defined.
Local Definition labels_contract `{Funext} (Y:Type)(c:flag_cells cap Y):c=point_labels (c.1 v01).
Proof. destruct c as [v [e t]]. revert t. revert e. revert v.
 snapply functionsV. intros xv01 xv11 xv21 xe011 xe111 xe211 xf111.
 snapply functionsE. intros pa0111 pa0112 pa1110 pa1112 pa2110 pa2111 pb1110 pc1110 pb1111 pc1111 pb1112 pc1112.
 snapply functionsF. intros qt11101 qt11102 qt11110 qt11112 qt11120 qt11121.
 change (xv11=xe011) in pa0111.
 change (xv21=xe011) in pa0112.
 change (xv01=xe111) in pa1110.
 change (xv21=xe111) in pa1112.
 change (xv01=xe211) in pa2110.
 change (xv11=xe211) in pa2111.
 change (xe011=xf111) in pb1110.
 change (xv01=xf111) in pc1110.
 change (xe111=xf111) in pb1111.
 change (xv11=xf111) in pc1111.
 change (xe211=xf111) in pb1112.
 change (xv21=xf111) in pc1112.
 change (FlagCells.triangle_relation pa0111 pb1110 pc1111) in qt11101.
 change (FlagCells.triangle_relation pa0112 pb1110 pc1112) in qt11102.
 change (FlagCells.triangle_relation pa1110 pb1111 pc1110) in qt11110.
 change (FlagCells.triangle_relation pa1112 pb1111 pc1112) in qt11112.
 change (FlagCells.triangle_relation pa2110 pb1112 pc1110) in qt11120.
 change (FlagCells.triangle_relation pa2111 pb1112 pc1111) in qt11121.
 destruct pa1110.
 destruct pa1112.
 destruct pa0112.
 destruct pa0111.
 destruct pa2110.
 destruct pb1110.
 move qt11101 before pc1111. revert dependent pc1111. snapply (erase_triangle_edge (inr tt)). intro qt11121.
 move qt11102 before pc1112. revert dependent pc1112. snapply (erase_triangle_edge (inr tt)). intro qt11112.
 move qt11112 before pb1111. revert dependent pb1111. snapply (erase_triangle_edge (inl false)). intro qt11110.
 move qt11110 before pc1110. revert dependent pc1110. snapply (erase_triangle_edge (inr tt)). intro qt11120.
 move qt11120 before pb1112. revert dependent pb1112. snapply (erase_triangle_edge (inl false)). intro qt11121.
 move qt11121 before pa2111. revert dependent pa2111. snapply (erase_triangle_edge (inl true)).
 reflexivity. Qed.
Local Definition cap_contract `{Funext}:Contr (flag_realization cap).
Proof. pose (root:=@pushl _ _ _ (FlagCells.boundary_loop cap) (@fst F Circle) (coeq v01)). refine (Build_Contr _ root _). assert (p:const root=idmap). { apply (equiv_inj (flag_cells_equiv cap _)). exact (labels_contract _ (flag_cells_equiv cap _ (const root)) @ (labels_contract _ (flag_cells_equiv cap _ idmap))^). } exact (ap10 p). Qed.
Definition closed_vertex (v:UnitVertex):Bool := match v with
 | V_v00=>false
 | V_v01=>true
 | V_v10=>false
 | V_v11=>true
 | V_v20=>false
 | V_v21=>true
 | V_e000=>false
 | V_e001=>false
 | V_e010=>false
 | V_e011=>true
 | V_e100=>false
 | V_e101=>false
 | V_e110=>false
 | V_e111=>true
 | V_e200=>false
 | V_e201=>false
 | V_e210=>false
 | V_e211=>true
 | V_f000=>false
 | V_f100=>false
 | V_f010=>false
 | V_f110=>false
 | V_f001=>false
 | V_f101=>false
 | V_f011=>false
 | V_f111=>true
 end.
Local Definition P:=flag_subcomplex full_presentation closed_vertex.
Local Definition includeV (x:V):flag_vertex P.
Proof. destruct x.
 - exists (V_v01). reflexivity.
 - exists (V_v11). reflexivity.
 - exists (V_v21). reflexivity.
 - exists (V_e011). reflexivity.
 - exists (V_e111). reflexivity.
 - exists (V_e211). reflexivity.
 - exists (V_f111). reflexivity.
Defined.
Local Definition selectV (x:flag_vertex P):V.
Proof. destruct x as [x p]. destruct x.
 - first [discriminate p].
 - exact v01.
 - first [discriminate p].
 - exact v11.
 - first [discriminate p].
 - exact v21.
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - exact e011.
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - exact e111.
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - exact e211.
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - first [discriminate p].
 - exact f111.
Defined.
Local Definition enumV : V<~>flag_vertex P.
Proof. refine (equiv_adjointify includeV selectV _ _).
 - intros [x p]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p ].
 - intros []; reflexivity. Defined.
Local Definition includeE (x:E):flag_edge P.
Proof. destruct x.
 - exists (E_a0111). split; reflexivity.
 - exists (E_a0112). split; reflexivity.
 - exists (E_a1110). split; reflexivity.
 - exists (E_a1112). split; reflexivity.
 - exists (E_a2110). split; reflexivity.
 - exists (E_a2111). split; reflexivity.
 - exists (E_b1110). split; reflexivity.
 - exists (E_c1110). split; reflexivity.
 - exists (E_b1111). split; reflexivity.
 - exists (E_c1111). split; reflexivity.
 - exists (E_b1112). split; reflexivity.
 - exists (E_c1112). split; reflexivity.
Defined.
Local Definition selectE (x:flag_edge P):E.
Proof. destruct x as [x [p q]]. destruct x.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact a0111.
 - exact a0112.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact a1110.
 - exact a1112.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact a2110.
 - exact a2111.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - exact b1110.
 - exact c1110.
 - exact b1111.
 - exact c1111.
 - exact b1112.
 - exact c1112.
Defined.
Local Definition enumE : E<~>flag_edge P.
Proof. refine (equiv_adjointify includeE selectE _ _).
 - intros [x [p q]]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q ].
 - intros []; reflexivity. Defined.
Local Definition includeF (x:F):flag_triangle P.
Proof. destruct x.
 - exists (inl F_t11101). repeat split; reflexivity.
 - exists (inl F_t11102). repeat split; reflexivity.
 - exists (inl F_t11110). repeat split; reflexivity.
 - exists (inl F_t11112). repeat split; reflexivity.
 - exists (inl F_t11120). repeat split; reflexivity.
 - exists (inl F_t11121). repeat split; reflexivity.
Defined.
Local Definition selectF (x:flag_triangle P):F.
Proof. destruct x as [x [p [q u]]]. destruct x as [[]|[]].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t11101.
 - exact t11102.
 - exact t11110.
 - exact t11112.
 - exact t11120.
 - exact t11121.
 - first [discriminate p|discriminate q|discriminate u].
Defined.
Local Definition enumF : F<~>flag_triangle P.
Proof. refine (equiv_adjointify includeF selectF _ _).
 - intros [x [p [q u]]]. destruct x as [[]|[]]; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q | discriminate u].
 - intros []; reflexivity. Defined.
Local Definition cells_chart `{Univalence}:cap=P.
Proof. refine (SignedFlags.presentation_path cap P enumV enumE enumF _ _ _ _ _ _).1. all:try (intros [];apply path_sigma_hprop;reflexivity). apply hset_decpaths. intros x y. destruct x,y; first [left;reflexivity|right;discriminate]. Defined.
Definition closed_cap_contract `{Univalence}:Contr (flag_realization (flag_subcomplex full_presentation closed_vertex)) := transport (fun T=>Contr (flag_realization T)) cells_chart cap_contract.
End FacePlus.

Module FaceMinus.
Inductive V := v00 | v01 | v10 | v11 | v20 | v21 | e000 | e001 | e010 | e011 | e100 | e101 | e110 | e111 | e200 | e201 | e210 | e211 | f000 | f100 | f010 | f110 | f001 | f101 | f011.
Inductive E := a0001 | a0002 | a0011 | a0012 | a0101 | a0102 | a0111 | a0112 | a1000 | a1002 | a1010 | a1012 | a1100 | a1102 | a1110 | a1112 | a2000 | a2001 | a2010 | a2011 | a2100 | a2101 | a2110 | a2111 | b0000 | c0000 | b0001 | c0001 | b0002 | c0002 | b1000 | c1000 | b1001 | c1001 | b1002 | c1002 | b0100 | c0100 | b0101 | c0101 | b0102 | c0102 | b1100 | c1100 | b1101 | c1101 | b1102 | c1102 | b0010 | c0010 | b0011 | c0011 | b0012 | c0012 | b1010 | c1010 | b1011 | c1011 | b1012 | c1012 | b0110 | c0110 | b0111 | c0111 | b0112 | c0112.
Inductive F := t00001 | t00002 | t00010 | t00012 | t00020 | t00021 | t10001 | t10002 | t10010 | t10012 | t10020 | t10021 | t01001 | t01002 | t01010 | t01012 | t01020 | t01021 | t11001 | t11002 | t11010 | t11012 | t11020 | t11021 | t00101 | t00102 | t00110 | t00112 | t00120 | t00121 | t10101 | t10102 | t10110 | t10112 | t10120 | t10121 | t01101 | t01102 | t01110 | t01112 | t01120 | t01121.
Local Definition src (x:E):V := match x with
 | a0001=>v10
 | a0002=>v20
 | a0011=>v10
 | a0012=>v21
 | a0101=>v11
 | a0102=>v20
 | a0111=>v11
 | a0112=>v21
 | a1000=>v00
 | a1002=>v20
 | a1010=>v00
 | a1012=>v21
 | a1100=>v01
 | a1102=>v20
 | a1110=>v01
 | a1112=>v21
 | a2000=>v00
 | a2001=>v10
 | a2010=>v00
 | a2011=>v11
 | a2100=>v01
 | a2101=>v10
 | a2110=>v01
 | a2111=>v11
 | b0000=>e000
 | c0000=>v00
 | b0001=>e100
 | c0001=>v10
 | b0002=>e200
 | c0002=>v20
 | b1000=>e000
 | c1000=>v01
 | b1001=>e110
 | c1001=>v10
 | b1002=>e210
 | c1002=>v20
 | b0100=>e010
 | c0100=>v00
 | b0101=>e100
 | c0101=>v11
 | b0102=>e201
 | c0102=>v20
 | b1100=>e010
 | c1100=>v01
 | b1101=>e110
 | c1101=>v11
 | b1102=>e211
 | c1102=>v20
 | b0010=>e001
 | c0010=>v00
 | b0011=>e101
 | c0011=>v10
 | b0012=>e200
 | c0012=>v21
 | b1010=>e001
 | c1010=>v01
 | b1011=>e111
 | c1011=>v10
 | b1012=>e210
 | c1012=>v21
 | b0110=>e011
 | c0110=>v00
 | b0111=>e101
 | c0111=>v11
 | b0112=>e201
 | c0112=>v21
 end.
Local Definition tgt (x:E):V := match x with
 | a0001=>e000
 | a0002=>e000
 | a0011=>e001
 | a0012=>e001
 | a0101=>e010
 | a0102=>e010
 | a0111=>e011
 | a0112=>e011
 | a1000=>e100
 | a1002=>e100
 | a1010=>e101
 | a1012=>e101
 | a1100=>e110
 | a1102=>e110
 | a1110=>e111
 | a1112=>e111
 | a2000=>e200
 | a2001=>e200
 | a2010=>e201
 | a2011=>e201
 | a2100=>e210
 | a2101=>e210
 | a2110=>e211
 | a2111=>e211
 | b0000=>f000
 | c0000=>f000
 | b0001=>f000
 | c0001=>f000
 | b0002=>f000
 | c0002=>f000
 | b1000=>f100
 | c1000=>f100
 | b1001=>f100
 | c1001=>f100
 | b1002=>f100
 | c1002=>f100
 | b0100=>f010
 | c0100=>f010
 | b0101=>f010
 | c0101=>f010
 | b0102=>f010
 | c0102=>f010
 | b1100=>f110
 | c1100=>f110
 | b1101=>f110
 | c1101=>f110
 | b1102=>f110
 | c1102=>f110
 | b0010=>f001
 | c0010=>f001
 | b0011=>f001
 | c0011=>f001
 | b0012=>f001
 | c0012=>f001
 | b1010=>f101
 | c1010=>f101
 | b1011=>f101
 | c1011=>f101
 | b1012=>f101
 | c1012=>f101
 | b0110=>f011
 | c0110=>f011
 | b0111=>f011
 | c0111=>f011
 | b0112=>f011
 | c0112=>f011
 end.
Local Definition first (x:F):E := match x with
 | t00001=>a0001
 | t00002=>a0002
 | t00010=>a1000
 | t00012=>a1002
 | t00020=>a2000
 | t00021=>a2001
 | t10001=>a0001
 | t10002=>a0002
 | t10010=>a1100
 | t10012=>a1102
 | t10020=>a2100
 | t10021=>a2101
 | t01001=>a0101
 | t01002=>a0102
 | t01010=>a1000
 | t01012=>a1002
 | t01020=>a2010
 | t01021=>a2011
 | t11001=>a0101
 | t11002=>a0102
 | t11010=>a1100
 | t11012=>a1102
 | t11020=>a2110
 | t11021=>a2111
 | t00101=>a0011
 | t00102=>a0012
 | t00110=>a1010
 | t00112=>a1012
 | t00120=>a2000
 | t00121=>a2001
 | t10101=>a0011
 | t10102=>a0012
 | t10110=>a1110
 | t10112=>a1112
 | t10120=>a2100
 | t10121=>a2101
 | t01101=>a0111
 | t01102=>a0112
 | t01110=>a1010
 | t01112=>a1012
 | t01120=>a2010
 | t01121=>a2011
 end.
Local Definition last (x:F):E := match x with
 | t00001=>b0000
 | t00002=>b0000
 | t00010=>b0001
 | t00012=>b0001
 | t00020=>b0002
 | t00021=>b0002
 | t10001=>b1000
 | t10002=>b1000
 | t10010=>b1001
 | t10012=>b1001
 | t10020=>b1002
 | t10021=>b1002
 | t01001=>b0100
 | t01002=>b0100
 | t01010=>b0101
 | t01012=>b0101
 | t01020=>b0102
 | t01021=>b0102
 | t11001=>b1100
 | t11002=>b1100
 | t11010=>b1101
 | t11012=>b1101
 | t11020=>b1102
 | t11021=>b1102
 | t00101=>b0010
 | t00102=>b0010
 | t00110=>b0011
 | t00112=>b0011
 | t00120=>b0012
 | t00121=>b0012
 | t10101=>b1010
 | t10102=>b1010
 | t10110=>b1011
 | t10112=>b1011
 | t10120=>b1012
 | t10121=>b1012
 | t01101=>b0110
 | t01102=>b0110
 | t01110=>b0111
 | t01112=>b0111
 | t01120=>b0112
 | t01121=>b0112
 end.
Local Definition long (x:F):E := match x with
 | t00001=>c0001
 | t00002=>c0002
 | t00010=>c0000
 | t00012=>c0002
 | t00020=>c0000
 | t00021=>c0001
 | t10001=>c1001
 | t10002=>c1002
 | t10010=>c1000
 | t10012=>c1002
 | t10020=>c1000
 | t10021=>c1001
 | t01001=>c0101
 | t01002=>c0102
 | t01010=>c0100
 | t01012=>c0102
 | t01020=>c0100
 | t01021=>c0101
 | t11001=>c1101
 | t11002=>c1102
 | t11010=>c1100
 | t11012=>c1102
 | t11020=>c1100
 | t11021=>c1101
 | t00101=>c0011
 | t00102=>c0012
 | t00110=>c0010
 | t00112=>c0012
 | t00120=>c0010
 | t00121=>c0011
 | t10101=>c1011
 | t10102=>c1012
 | t10110=>c1010
 | t10112=>c1012
 | t10120=>c1010
 | t10121=>c1011
 | t01101=>c0111
 | t01102=>c0112
 | t01110=>c0110
 | t01112=>c0112
 | t01120=>c0110
 | t01121=>c0111
 end.
Local Definition cap:FlagPresentation.
Proof. refine (Build_FlagPresentation V E src tgt F first last long _ _ _); intros []; reflexivity. Defined.
Local Definition functionsV `{Funext} (P:V->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xv00:P v00) (xv01:P v01) (xv10:P v10) (xv11:P v11) (xv20:P v20) (xv21:P v21) (xe000:P e000) (xe001:P e001) (xe010:P e010) (xe011:P e011) (xe100:P e100) (xe101:P e101) (xe110:P e110) (xe111:P e111) (xe200:P e200) (xe201:P e201) (xe210:P e210) (xe211:P e211) (xf000:P f000) (xf100:P f100) (xf010:P f010) (xf110:P f110) (xf001:P f001) (xf101:P f101) (xf011:P f011), Q (fun i => match i as j return P j with
 | v00=>xv00
 | v01=>xv01
 | v10=>xv10
 | v11=>xv11
 | v20=>xv20
 | v21=>xv21
 | e000=>xe000
 | e001=>xe001
 | e010=>xe010
 | e011=>xe011
 | e100=>xe100
 | e101=>xe101
 | e110=>xe110
 | e111=>xe111
 | e200=>xe200
 | e201=>xe201
 | e210=>xe210
 | e211=>xe211
 | f000=>xf000
 | f100=>xf100
 | f010=>xf010
 | f110=>xf110
 | f001=>xf001
 | f101=>xf101
 | f011=>xf011
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f v00) (f v01) (f v10) (f v11) (f v20) (f v21) (f e000) (f e001) (f e010) (f e011) (f e100) (f e101) (f e110) (f e111) (f e200) (f e201) (f e210) (f e211) (f f000) (f f100) (f f010) (f f110) (f f001) (f f101) (f f011))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsE `{Funext} (P:E->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xa0001:P a0001) (xa0002:P a0002) (xa0011:P a0011) (xa0012:P a0012) (xa0101:P a0101) (xa0102:P a0102) (xa0111:P a0111) (xa0112:P a0112) (xa1000:P a1000) (xa1002:P a1002) (xa1010:P a1010) (xa1012:P a1012) (xa1100:P a1100) (xa1102:P a1102) (xa1110:P a1110) (xa1112:P a1112) (xa2000:P a2000) (xa2001:P a2001) (xa2010:P a2010) (xa2011:P a2011) (xa2100:P a2100) (xa2101:P a2101) (xa2110:P a2110) (xa2111:P a2111) (xb0000:P b0000) (xc0000:P c0000) (xb0001:P b0001) (xc0001:P c0001) (xb0002:P b0002) (xc0002:P c0002) (xb1000:P b1000) (xc1000:P c1000) (xb1001:P b1001) (xc1001:P c1001) (xb1002:P b1002) (xc1002:P c1002) (xb0100:P b0100) (xc0100:P c0100) (xb0101:P b0101) (xc0101:P c0101) (xb0102:P b0102) (xc0102:P c0102) (xb1100:P b1100) (xc1100:P c1100) (xb1101:P b1101) (xc1101:P c1101) (xb1102:P b1102) (xc1102:P c1102) (xb0010:P b0010) (xc0010:P c0010) (xb0011:P b0011) (xc0011:P c0011) (xb0012:P b0012) (xc0012:P c0012) (xb1010:P b1010) (xc1010:P c1010) (xb1011:P b1011) (xc1011:P c1011) (xb1012:P b1012) (xc1012:P c1012) (xb0110:P b0110) (xc0110:P c0110) (xb0111:P b0111) (xc0111:P c0111) (xb0112:P b0112) (xc0112:P c0112), Q (fun i => match i as j return P j with
 | a0001=>xa0001
 | a0002=>xa0002
 | a0011=>xa0011
 | a0012=>xa0012
 | a0101=>xa0101
 | a0102=>xa0102
 | a0111=>xa0111
 | a0112=>xa0112
 | a1000=>xa1000
 | a1002=>xa1002
 | a1010=>xa1010
 | a1012=>xa1012
 | a1100=>xa1100
 | a1102=>xa1102
 | a1110=>xa1110
 | a1112=>xa1112
 | a2000=>xa2000
 | a2001=>xa2001
 | a2010=>xa2010
 | a2011=>xa2011
 | a2100=>xa2100
 | a2101=>xa2101
 | a2110=>xa2110
 | a2111=>xa2111
 | b0000=>xb0000
 | c0000=>xc0000
 | b0001=>xb0001
 | c0001=>xc0001
 | b0002=>xb0002
 | c0002=>xc0002
 | b1000=>xb1000
 | c1000=>xc1000
 | b1001=>xb1001
 | c1001=>xc1001
 | b1002=>xb1002
 | c1002=>xc1002
 | b0100=>xb0100
 | c0100=>xc0100
 | b0101=>xb0101
 | c0101=>xc0101
 | b0102=>xb0102
 | c0102=>xc0102
 | b1100=>xb1100
 | c1100=>xc1100
 | b1101=>xb1101
 | c1101=>xc1101
 | b1102=>xb1102
 | c1102=>xc1102
 | b0010=>xb0010
 | c0010=>xc0010
 | b0011=>xb0011
 | c0011=>xc0011
 | b0012=>xb0012
 | c0012=>xc0012
 | b1010=>xb1010
 | c1010=>xc1010
 | b1011=>xb1011
 | c1011=>xc1011
 | b1012=>xb1012
 | c1012=>xc1012
 | b0110=>xb0110
 | c0110=>xc0110
 | b0111=>xb0111
 | c0111=>xc0111
 | b0112=>xb0112
 | c0112=>xc0112
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f a0001) (f a0002) (f a0011) (f a0012) (f a0101) (f a0102) (f a0111) (f a0112) (f a1000) (f a1002) (f a1010) (f a1012) (f a1100) (f a1102) (f a1110) (f a1112) (f a2000) (f a2001) (f a2010) (f a2011) (f a2100) (f a2101) (f a2110) (f a2111) (f b0000) (f c0000) (f b0001) (f c0001) (f b0002) (f c0002) (f b1000) (f c1000) (f b1001) (f c1001) (f b1002) (f c1002) (f b0100) (f c0100) (f b0101) (f c0101) (f b0102) (f c0102) (f b1100) (f c1100) (f b1101) (f c1101) (f b1102) (f c1102) (f b0010) (f c0010) (f b0011) (f c0011) (f b0012) (f c0012) (f b1010) (f c1010) (f b1011) (f c1011) (f b1012) (f c1012) (f b0110) (f c0110) (f b0111) (f c0111) (f b0112) (f c0112))). apply path_forall. intros []; reflexivity. Defined.
Local Definition functionsF `{Funext} (P:F->Type)(Q:(forall i,P i)->Type)
 (cases:forall (xt00001:P t00001) (xt00002:P t00002) (xt00010:P t00010) (xt00012:P t00012) (xt00020:P t00020) (xt00021:P t00021) (xt10001:P t10001) (xt10002:P t10002) (xt10010:P t10010) (xt10012:P t10012) (xt10020:P t10020) (xt10021:P t10021) (xt01001:P t01001) (xt01002:P t01002) (xt01010:P t01010) (xt01012:P t01012) (xt01020:P t01020) (xt01021:P t01021) (xt11001:P t11001) (xt11002:P t11002) (xt11010:P t11010) (xt11012:P t11012) (xt11020:P t11020) (xt11021:P t11021) (xt00101:P t00101) (xt00102:P t00102) (xt00110:P t00110) (xt00112:P t00112) (xt00120:P t00120) (xt00121:P t00121) (xt10101:P t10101) (xt10102:P t10102) (xt10110:P t10110) (xt10112:P t10112) (xt10120:P t10120) (xt10121:P t10121) (xt01101:P t01101) (xt01102:P t01102) (xt01110:P t01110) (xt01112:P t01112) (xt01120:P t01120) (xt01121:P t01121), Q (fun i => match i as j return P j with
 | t00001=>xt00001
 | t00002=>xt00002
 | t00010=>xt00010
 | t00012=>xt00012
 | t00020=>xt00020
 | t00021=>xt00021
 | t10001=>xt10001
 | t10002=>xt10002
 | t10010=>xt10010
 | t10012=>xt10012
 | t10020=>xt10020
 | t10021=>xt10021
 | t01001=>xt01001
 | t01002=>xt01002
 | t01010=>xt01010
 | t01012=>xt01012
 | t01020=>xt01020
 | t01021=>xt01021
 | t11001=>xt11001
 | t11002=>xt11002
 | t11010=>xt11010
 | t11012=>xt11012
 | t11020=>xt11020
 | t11021=>xt11021
 | t00101=>xt00101
 | t00102=>xt00102
 | t00110=>xt00110
 | t00112=>xt00112
 | t00120=>xt00120
 | t00121=>xt00121
 | t10101=>xt10101
 | t10102=>xt10102
 | t10110=>xt10110
 | t10112=>xt10112
 | t10120=>xt10120
 | t10121=>xt10121
 | t01101=>xt01101
 | t01102=>xt01102
 | t01110=>xt01110
 | t01112=>xt01112
 | t01120=>xt01120
 | t01121=>xt01121
 end)) : forall f,Q f.
Proof. intro f. refine (transport Q _ (cases (f t00001) (f t00002) (f t00010) (f t00012) (f t00020) (f t00021) (f t10001) (f t10002) (f t10010) (f t10012) (f t10020) (f t10021) (f t01001) (f t01002) (f t01010) (f t01012) (f t01020) (f t01021) (f t11001) (f t11002) (f t11010) (f t11012) (f t11020) (f t11021) (f t00101) (f t00102) (f t00110) (f t00112) (f t00120) (f t00121) (f t10101) (f t10102) (f t10110) (f t10112) (f t10120) (f t10121) (f t01101) (f t01102) (f t01110) (f t01112) (f t01120) (f t01121))). apply path_forall. intros []; reflexivity. Defined.
Local Definition point_labels {Y:Type}(y:Y): flag_cells cap Y.
Proof. exists (fun i=>match i return Y with | v00=>y | v01=>y | v10=>y | v11=>y | v20=>y | v21=>y | e000=>y | e001=>y | e010=>y | e011=>y | e100=>y | e101=>y | e110=>y | e111=>y | e200=>y | e201=>y | e210=>y | e211=>y | f000=>y | f100=>y | f010=>y | f110=>y | f001=>y | f101=>y | f011=>y end). unshelve eexists; intros []; reflexivity. Defined.
Local Definition labels_contract `{Funext} (Y:Type)(c:flag_cells cap Y):c=point_labels (c.1 v00).
Proof. destruct c as [v [e t]]. revert t. revert e. revert v.
 snapply functionsV. intros xv00 xv01 xv10 xv11 xv20 xv21 xe000 xe001 xe010 xe011 xe100 xe101 xe110 xe111 xe200 xe201 xe210 xe211 xf000 xf100 xf010 xf110 xf001 xf101 xf011.
 snapply functionsE. intros pa0001 pa0002 pa0011 pa0012 pa0101 pa0102 pa0111 pa0112 pa1000 pa1002 pa1010 pa1012 pa1100 pa1102 pa1110 pa1112 pa2000 pa2001 pa2010 pa2011 pa2100 pa2101 pa2110 pa2111 pb0000 pc0000 pb0001 pc0001 pb0002 pc0002 pb1000 pc1000 pb1001 pc1001 pb1002 pc1002 pb0100 pc0100 pb0101 pc0101 pb0102 pc0102 pb1100 pc1100 pb1101 pc1101 pb1102 pc1102 pb0010 pc0010 pb0011 pc0011 pb0012 pc0012 pb1010 pc1010 pb1011 pc1011 pb1012 pc1012 pb0110 pc0110 pb0111 pc0111 pb0112 pc0112.
 snapply functionsF. intros qt00001 qt00002 qt00010 qt00012 qt00020 qt00021 qt10001 qt10002 qt10010 qt10012 qt10020 qt10021 qt01001 qt01002 qt01010 qt01012 qt01020 qt01021 qt11001 qt11002 qt11010 qt11012 qt11020 qt11021 qt00101 qt00102 qt00110 qt00112 qt00120 qt00121 qt10101 qt10102 qt10110 qt10112 qt10120 qt10121 qt01101 qt01102 qt01110 qt01112 qt01120 qt01121.
 change (xv10=xe000) in pa0001.
 change (xv20=xe000) in pa0002.
 change (xv10=xe001) in pa0011.
 change (xv21=xe001) in pa0012.
 change (xv11=xe010) in pa0101.
 change (xv20=xe010) in pa0102.
 change (xv11=xe011) in pa0111.
 change (xv21=xe011) in pa0112.
 change (xv00=xe100) in pa1000.
 change (xv20=xe100) in pa1002.
 change (xv00=xe101) in pa1010.
 change (xv21=xe101) in pa1012.
 change (xv01=xe110) in pa1100.
 change (xv20=xe110) in pa1102.
 change (xv01=xe111) in pa1110.
 change (xv21=xe111) in pa1112.
 change (xv00=xe200) in pa2000.
 change (xv10=xe200) in pa2001.
 change (xv00=xe201) in pa2010.
 change (xv11=xe201) in pa2011.
 change (xv01=xe210) in pa2100.
 change (xv10=xe210) in pa2101.
 change (xv01=xe211) in pa2110.
 change (xv11=xe211) in pa2111.
 change (xe000=xf000) in pb0000.
 change (xv00=xf000) in pc0000.
 change (xe100=xf000) in pb0001.
 change (xv10=xf000) in pc0001.
 change (xe200=xf000) in pb0002.
 change (xv20=xf000) in pc0002.
 change (xe000=xf100) in pb1000.
 change (xv01=xf100) in pc1000.
 change (xe110=xf100) in pb1001.
 change (xv10=xf100) in pc1001.
 change (xe210=xf100) in pb1002.
 change (xv20=xf100) in pc1002.
 change (xe010=xf010) in pb0100.
 change (xv00=xf010) in pc0100.
 change (xe100=xf010) in pb0101.
 change (xv11=xf010) in pc0101.
 change (xe201=xf010) in pb0102.
 change (xv20=xf010) in pc0102.
 change (xe010=xf110) in pb1100.
 change (xv01=xf110) in pc1100.
 change (xe110=xf110) in pb1101.
 change (xv11=xf110) in pc1101.
 change (xe211=xf110) in pb1102.
 change (xv20=xf110) in pc1102.
 change (xe001=xf001) in pb0010.
 change (xv00=xf001) in pc0010.
 change (xe101=xf001) in pb0011.
 change (xv10=xf001) in pc0011.
 change (xe200=xf001) in pb0012.
 change (xv21=xf001) in pc0012.
 change (xe001=xf101) in pb1010.
 change (xv01=xf101) in pc1010.
 change (xe111=xf101) in pb1011.
 change (xv10=xf101) in pc1011.
 change (xe210=xf101) in pb1012.
 change (xv21=xf101) in pc1012.
 change (xe011=xf011) in pb0110.
 change (xv00=xf011) in pc0110.
 change (xe101=xf011) in pb0111.
 change (xv11=xf011) in pc0111.
 change (xe201=xf011) in pb0112.
 change (xv21=xf011) in pc0112.
 change (FlagCells.triangle_relation pa0001 pb0000 pc0001) in qt00001.
 change (FlagCells.triangle_relation pa0002 pb0000 pc0002) in qt00002.
 change (FlagCells.triangle_relation pa1000 pb0001 pc0000) in qt00010.
 change (FlagCells.triangle_relation pa1002 pb0001 pc0002) in qt00012.
 change (FlagCells.triangle_relation pa2000 pb0002 pc0000) in qt00020.
 change (FlagCells.triangle_relation pa2001 pb0002 pc0001) in qt00021.
 change (FlagCells.triangle_relation pa0001 pb1000 pc1001) in qt10001.
 change (FlagCells.triangle_relation pa0002 pb1000 pc1002) in qt10002.
 change (FlagCells.triangle_relation pa1100 pb1001 pc1000) in qt10010.
 change (FlagCells.triangle_relation pa1102 pb1001 pc1002) in qt10012.
 change (FlagCells.triangle_relation pa2100 pb1002 pc1000) in qt10020.
 change (FlagCells.triangle_relation pa2101 pb1002 pc1001) in qt10021.
 change (FlagCells.triangle_relation pa0101 pb0100 pc0101) in qt01001.
 change (FlagCells.triangle_relation pa0102 pb0100 pc0102) in qt01002.
 change (FlagCells.triangle_relation pa1000 pb0101 pc0100) in qt01010.
 change (FlagCells.triangle_relation pa1002 pb0101 pc0102) in qt01012.
 change (FlagCells.triangle_relation pa2010 pb0102 pc0100) in qt01020.
 change (FlagCells.triangle_relation pa2011 pb0102 pc0101) in qt01021.
 change (FlagCells.triangle_relation pa0101 pb1100 pc1101) in qt11001.
 change (FlagCells.triangle_relation pa0102 pb1100 pc1102) in qt11002.
 change (FlagCells.triangle_relation pa1100 pb1101 pc1100) in qt11010.
 change (FlagCells.triangle_relation pa1102 pb1101 pc1102) in qt11012.
 change (FlagCells.triangle_relation pa2110 pb1102 pc1100) in qt11020.
 change (FlagCells.triangle_relation pa2111 pb1102 pc1101) in qt11021.
 change (FlagCells.triangle_relation pa0011 pb0010 pc0011) in qt00101.
 change (FlagCells.triangle_relation pa0012 pb0010 pc0012) in qt00102.
 change (FlagCells.triangle_relation pa1010 pb0011 pc0010) in qt00110.
 change (FlagCells.triangle_relation pa1012 pb0011 pc0012) in qt00112.
 change (FlagCells.triangle_relation pa2000 pb0012 pc0010) in qt00120.
 change (FlagCells.triangle_relation pa2001 pb0012 pc0011) in qt00121.
 change (FlagCells.triangle_relation pa0011 pb1010 pc1011) in qt10101.
 change (FlagCells.triangle_relation pa0012 pb1010 pc1012) in qt10102.
 change (FlagCells.triangle_relation pa1110 pb1011 pc1010) in qt10110.
 change (FlagCells.triangle_relation pa1112 pb1011 pc1012) in qt10112.
 change (FlagCells.triangle_relation pa2100 pb1012 pc1010) in qt10120.
 change (FlagCells.triangle_relation pa2101 pb1012 pc1011) in qt10121.
 change (FlagCells.triangle_relation pa0111 pb0110 pc0111) in qt01101.
 change (FlagCells.triangle_relation pa0112 pb0110 pc0112) in qt01102.
 change (FlagCells.triangle_relation pa1010 pb0111 pc0110) in qt01110.
 change (FlagCells.triangle_relation pa1012 pb0111 pc0112) in qt01112.
 change (FlagCells.triangle_relation pa2010 pb0112 pc0110) in qt01120.
 change (FlagCells.triangle_relation pa2011 pb0112 pc0111) in qt01121.
 destruct pa1000.
 destruct pa1002.
 destruct pa0002.
 destruct pa0001.
 destruct pa0011.
 destruct pa0012.
 destruct pa0102.
 destruct pa0101.
 destruct pa0111.
 destruct pa1010.
 destruct pa1102.
 destruct pa1100.
 destruct pa1110.
 destruct pa2000.
 destruct pa2010.
 destruct pa2100.
 destruct pa2110.
 destruct pb0000.
 destruct pb1000.
 destruct pb0100.
 destruct pb1100.
 destruct pb0010.
 destruct pb1010.
 destruct pb0110.
 move qt00001 before pc0001. revert dependent pc0001. snapply (erase_triangle_edge (inr tt)). intro qt00021.
 move qt00002 before pc0002. revert dependent pc0002. snapply (erase_triangle_edge (inr tt)). intro qt00012.
 move qt00012 before pb0001. revert dependent pb0001. snapply (erase_triangle_edge (inl false)). intro qt00010.
 move qt00010 before pc0000. revert dependent pc0000. snapply (erase_triangle_edge (inr tt)). intro qt00020.
 move qt00020 before pb0002. revert dependent pb0002. snapply (erase_triangle_edge (inl false)). intro qt00021.
 move qt00021 before pa2001. revert dependent pa2001. snapply (erase_triangle_edge (inl true)). intro qt00121.
 move qt10001 before pc1001. revert dependent pc1001. snapply (erase_triangle_edge (inr tt)). intro qt10021.
 move qt10002 before pc1002. revert dependent pc1002. snapply (erase_triangle_edge (inr tt)). intro qt10012.
 move qt10012 before pb1001. revert dependent pb1001. snapply (erase_triangle_edge (inl false)). intro qt10010.
 move qt10010 before pc1000. revert dependent pc1000. snapply (erase_triangle_edge (inr tt)). intro qt10020.
 move qt10020 before pb1002. revert dependent pb1002. snapply (erase_triangle_edge (inl false)). intro qt10021.
 move qt10021 before pa2101. revert dependent pa2101. snapply (erase_triangle_edge (inl true)). intro qt10121.
 move qt01001 before pc0101. revert dependent pc0101. snapply (erase_triangle_edge (inr tt)). intro qt01021.
 move qt01002 before pc0102. revert dependent pc0102. snapply (erase_triangle_edge (inr tt)). intro qt01012.
 move qt01012 before pb0101. revert dependent pb0101. snapply (erase_triangle_edge (inl false)). intro qt01010.
 move qt01010 before pc0100. revert dependent pc0100. snapply (erase_triangle_edge (inr tt)). intro qt01020.
 move qt01020 before pb0102. revert dependent pb0102. snapply (erase_triangle_edge (inl false)). intro qt01021.
 move qt01021 before pa2011. revert dependent pa2011. snapply (erase_triangle_edge (inl true)). intro qt01121.
 move qt11001 before pc1101. revert dependent pc1101. snapply (erase_triangle_edge (inr tt)). intro qt11021.
 move qt11002 before pc1102. revert dependent pc1102. snapply (erase_triangle_edge (inr tt)). intro qt11012.
 move qt11012 before pb1101. revert dependent pb1101. snapply (erase_triangle_edge (inl false)). intro qt11010.
 move qt11010 before pc1100. revert dependent pc1100. snapply (erase_triangle_edge (inr tt)). intro qt11020.
 move qt11020 before pb1102. revert dependent pb1102. snapply (erase_triangle_edge (inl false)). intro qt11021.
 move qt11021 before pa2111. revert dependent pa2111. snapply (erase_triangle_edge (inl true)).
 move qt00101 before pc0011. revert dependent pc0011. snapply (erase_triangle_edge (inr tt)). intro qt00121.
 move qt00102 before pc0012. revert dependent pc0012. snapply (erase_triangle_edge (inr tt)). intro qt00112.
 move qt00121 before pb0012. revert dependent pb0012. snapply (erase_triangle_edge (inl false)). intro qt00120.
 move qt00120 before pc0010. revert dependent pc0010. snapply (erase_triangle_edge (inr tt)). intro qt00110.
 move qt00110 before pb0011. revert dependent pb0011. snapply (erase_triangle_edge (inl false)). intro qt00112.
 move qt00112 before pa1012. revert dependent pa1012. snapply (erase_triangle_edge (inl true)). intro qt01112.
 move qt10101 before pc1011. revert dependent pc1011. snapply (erase_triangle_edge (inr tt)). intro qt10121.
 move qt10102 before pc1012. revert dependent pc1012. snapply (erase_triangle_edge (inr tt)). intro qt10112.
 move qt10121 before pb1012. revert dependent pb1012. snapply (erase_triangle_edge (inl false)). intro qt10120.
 move qt10120 before pc1010. revert dependent pc1010. snapply (erase_triangle_edge (inr tt)). intro qt10110.
 move qt10110 before pb1011. revert dependent pb1011. snapply (erase_triangle_edge (inl false)). intro qt10112.
 move qt10112 before pa1112. revert dependent pa1112. snapply (erase_triangle_edge (inl true)).
 move qt01101 before pc0111. revert dependent pc0111. snapply (erase_triangle_edge (inr tt)). intro qt01121.
 move qt01121 before pb0112. revert dependent pb0112. snapply (erase_triangle_edge (inl false)). intro qt01120.
 move qt01120 before pc0110. revert dependent pc0110. snapply (erase_triangle_edge (inr tt)). intro qt01110.
 move qt01110 before pb0111. revert dependent pb0111. snapply (erase_triangle_edge (inl false)). intro qt01112.
 move qt01112 before pc0112. revert dependent pc0112. snapply (erase_triangle_edge (inr tt)). intro qt01102.
 move qt01102 before pa0112. revert dependent pa0112. snapply (erase_triangle_edge (inl true)).
 reflexivity. Qed.
Local Definition cap_contract `{Funext}:Contr (flag_realization cap).
Proof. pose (root:=@pushl _ _ _ (FlagCells.boundary_loop cap) (@fst F Circle) (coeq v00)). refine (Build_Contr _ root _). assert (p:const root=idmap). { apply (equiv_inj (flag_cells_equiv cap _)). exact (labels_contract _ (flag_cells_equiv cap _ (const root)) @ (labels_contract _ (flag_cells_equiv cap _ idmap))^). } exact (ap10 p). Qed.
Definition closed_vertex (v:UnitVertex):Bool := match v with
 | V_v00=>true
 | V_v01=>true
 | V_v10=>true
 | V_v11=>true
 | V_v20=>true
 | V_v21=>true
 | V_e000=>true
 | V_e001=>true
 | V_e010=>true
 | V_e011=>true
 | V_e100=>true
 | V_e101=>true
 | V_e110=>true
 | V_e111=>true
 | V_e200=>true
 | V_e201=>true
 | V_e210=>true
 | V_e211=>true
 | V_f000=>true
 | V_f100=>true
 | V_f010=>true
 | V_f110=>true
 | V_f001=>true
 | V_f101=>true
 | V_f011=>true
 | V_f111=>false
 end.
Local Definition P:=flag_subcomplex full_presentation closed_vertex.
Local Definition includeV (x:V):flag_vertex P.
Proof. destruct x.
 - exists (V_v00). reflexivity.
 - exists (V_v01). reflexivity.
 - exists (V_v10). reflexivity.
 - exists (V_v11). reflexivity.
 - exists (V_v20). reflexivity.
 - exists (V_v21). reflexivity.
 - exists (V_e000). reflexivity.
 - exists (V_e001). reflexivity.
 - exists (V_e010). reflexivity.
 - exists (V_e011). reflexivity.
 - exists (V_e100). reflexivity.
 - exists (V_e101). reflexivity.
 - exists (V_e110). reflexivity.
 - exists (V_e111). reflexivity.
 - exists (V_e200). reflexivity.
 - exists (V_e201). reflexivity.
 - exists (V_e210). reflexivity.
 - exists (V_e211). reflexivity.
 - exists (V_f000). reflexivity.
 - exists (V_f100). reflexivity.
 - exists (V_f010). reflexivity.
 - exists (V_f110). reflexivity.
 - exists (V_f001). reflexivity.
 - exists (V_f101). reflexivity.
 - exists (V_f011). reflexivity.
Defined.
Local Definition selectV (x:flag_vertex P):V.
Proof. destruct x as [x p]. destruct x.
 - exact v00.
 - exact v01.
 - exact v10.
 - exact v11.
 - exact v20.
 - exact v21.
 - exact e000.
 - exact e001.
 - exact e010.
 - exact e011.
 - exact e100.
 - exact e101.
 - exact e110.
 - exact e111.
 - exact e200.
 - exact e201.
 - exact e210.
 - exact e211.
 - exact f000.
 - exact f100.
 - exact f010.
 - exact f110.
 - exact f001.
 - exact f101.
 - exact f011.
 - first [discriminate p].
Defined.
Local Definition enumV : V<~>flag_vertex P.
Proof. refine (equiv_adjointify includeV selectV _ _).
 - intros [x p]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p ].
 - intros []; reflexivity. Defined.
Local Definition includeE (x:E):flag_edge P.
Proof. destruct x.
 - exists (E_a0001). split; reflexivity.
 - exists (E_a0002). split; reflexivity.
 - exists (E_a0011). split; reflexivity.
 - exists (E_a0012). split; reflexivity.
 - exists (E_a0101). split; reflexivity.
 - exists (E_a0102). split; reflexivity.
 - exists (E_a0111). split; reflexivity.
 - exists (E_a0112). split; reflexivity.
 - exists (E_a1000). split; reflexivity.
 - exists (E_a1002). split; reflexivity.
 - exists (E_a1010). split; reflexivity.
 - exists (E_a1012). split; reflexivity.
 - exists (E_a1100). split; reflexivity.
 - exists (E_a1102). split; reflexivity.
 - exists (E_a1110). split; reflexivity.
 - exists (E_a1112). split; reflexivity.
 - exists (E_a2000). split; reflexivity.
 - exists (E_a2001). split; reflexivity.
 - exists (E_a2010). split; reflexivity.
 - exists (E_a2011). split; reflexivity.
 - exists (E_a2100). split; reflexivity.
 - exists (E_a2101). split; reflexivity.
 - exists (E_a2110). split; reflexivity.
 - exists (E_a2111). split; reflexivity.
 - exists (E_b0000). split; reflexivity.
 - exists (E_c0000). split; reflexivity.
 - exists (E_b0001). split; reflexivity.
 - exists (E_c0001). split; reflexivity.
 - exists (E_b0002). split; reflexivity.
 - exists (E_c0002). split; reflexivity.
 - exists (E_b1000). split; reflexivity.
 - exists (E_c1000). split; reflexivity.
 - exists (E_b1001). split; reflexivity.
 - exists (E_c1001). split; reflexivity.
 - exists (E_b1002). split; reflexivity.
 - exists (E_c1002). split; reflexivity.
 - exists (E_b0100). split; reflexivity.
 - exists (E_c0100). split; reflexivity.
 - exists (E_b0101). split; reflexivity.
 - exists (E_c0101). split; reflexivity.
 - exists (E_b0102). split; reflexivity.
 - exists (E_c0102). split; reflexivity.
 - exists (E_b1100). split; reflexivity.
 - exists (E_c1100). split; reflexivity.
 - exists (E_b1101). split; reflexivity.
 - exists (E_c1101). split; reflexivity.
 - exists (E_b1102). split; reflexivity.
 - exists (E_c1102). split; reflexivity.
 - exists (E_b0010). split; reflexivity.
 - exists (E_c0010). split; reflexivity.
 - exists (E_b0011). split; reflexivity.
 - exists (E_c0011). split; reflexivity.
 - exists (E_b0012). split; reflexivity.
 - exists (E_c0012). split; reflexivity.
 - exists (E_b1010). split; reflexivity.
 - exists (E_c1010). split; reflexivity.
 - exists (E_b1011). split; reflexivity.
 - exists (E_c1011). split; reflexivity.
 - exists (E_b1012). split; reflexivity.
 - exists (E_c1012). split; reflexivity.
 - exists (E_b0110). split; reflexivity.
 - exists (E_c0110). split; reflexivity.
 - exists (E_b0111). split; reflexivity.
 - exists (E_c0111). split; reflexivity.
 - exists (E_b0112). split; reflexivity.
 - exists (E_c0112). split; reflexivity.
Defined.
Local Definition selectE (x:flag_edge P):E.
Proof. destruct x as [x [p q]]. destruct x.
 - exact a0001.
 - exact a0002.
 - exact a0011.
 - exact a0012.
 - exact a0101.
 - exact a0102.
 - exact a0111.
 - exact a0112.
 - exact a1000.
 - exact a1002.
 - exact a1010.
 - exact a1012.
 - exact a1100.
 - exact a1102.
 - exact a1110.
 - exact a1112.
 - exact a2000.
 - exact a2001.
 - exact a2010.
 - exact a2011.
 - exact a2100.
 - exact a2101.
 - exact a2110.
 - exact a2111.
 - exact b0000.
 - exact c0000.
 - exact b0001.
 - exact c0001.
 - exact b0002.
 - exact c0002.
 - exact b1000.
 - exact c1000.
 - exact b1001.
 - exact c1001.
 - exact b1002.
 - exact c1002.
 - exact b0100.
 - exact c0100.
 - exact b0101.
 - exact c0101.
 - exact b0102.
 - exact c0102.
 - exact b1100.
 - exact c1100.
 - exact b1101.
 - exact c1101.
 - exact b1102.
 - exact c1102.
 - exact b0010.
 - exact c0010.
 - exact b0011.
 - exact c0011.
 - exact b0012.
 - exact c0012.
 - exact b1010.
 - exact c1010.
 - exact b1011.
 - exact c1011.
 - exact b1012.
 - exact c1012.
 - exact b0110.
 - exact c0110.
 - exact b0111.
 - exact c0111.
 - exact b0112.
 - exact c0112.
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
 - first [discriminate p|discriminate q].
Defined.
Local Definition enumE : E<~>flag_edge P.
Proof. refine (equiv_adjointify includeE selectE _ _).
 - intros [x [p q]]. destruct x; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q ].
 - intros []; reflexivity. Defined.
Local Definition includeF (x:F):flag_triangle P.
Proof. destruct x.
 - exists (inr tt). repeat split; reflexivity.
 - exists (inl F_t00002). repeat split; reflexivity.
 - exists (inl F_t00010). repeat split; reflexivity.
 - exists (inl F_t00012). repeat split; reflexivity.
 - exists (inl F_t00020). repeat split; reflexivity.
 - exists (inl F_t00021). repeat split; reflexivity.
 - exists (inl F_t10001). repeat split; reflexivity.
 - exists (inl F_t10002). repeat split; reflexivity.
 - exists (inl F_t10010). repeat split; reflexivity.
 - exists (inl F_t10012). repeat split; reflexivity.
 - exists (inl F_t10020). repeat split; reflexivity.
 - exists (inl F_t10021). repeat split; reflexivity.
 - exists (inl F_t01001). repeat split; reflexivity.
 - exists (inl F_t01002). repeat split; reflexivity.
 - exists (inl F_t01010). repeat split; reflexivity.
 - exists (inl F_t01012). repeat split; reflexivity.
 - exists (inl F_t01020). repeat split; reflexivity.
 - exists (inl F_t01021). repeat split; reflexivity.
 - exists (inl F_t11001). repeat split; reflexivity.
 - exists (inl F_t11002). repeat split; reflexivity.
 - exists (inl F_t11010). repeat split; reflexivity.
 - exists (inl F_t11012). repeat split; reflexivity.
 - exists (inl F_t11020). repeat split; reflexivity.
 - exists (inl F_t11021). repeat split; reflexivity.
 - exists (inl F_t00101). repeat split; reflexivity.
 - exists (inl F_t00102). repeat split; reflexivity.
 - exists (inl F_t00110). repeat split; reflexivity.
 - exists (inl F_t00112). repeat split; reflexivity.
 - exists (inl F_t00120). repeat split; reflexivity.
 - exists (inl F_t00121). repeat split; reflexivity.
 - exists (inl F_t10101). repeat split; reflexivity.
 - exists (inl F_t10102). repeat split; reflexivity.
 - exists (inl F_t10110). repeat split; reflexivity.
 - exists (inl F_t10112). repeat split; reflexivity.
 - exists (inl F_t10120). repeat split; reflexivity.
 - exists (inl F_t10121). repeat split; reflexivity.
 - exists (inl F_t01101). repeat split; reflexivity.
 - exists (inl F_t01102). repeat split; reflexivity.
 - exists (inl F_t01110). repeat split; reflexivity.
 - exists (inl F_t01112). repeat split; reflexivity.
 - exists (inl F_t01120). repeat split; reflexivity.
 - exists (inl F_t01121). repeat split; reflexivity.
Defined.
Local Definition selectF (x:flag_triangle P):F.
Proof. destruct x as [x [p [q u]]]. destruct x as [[]|[]].
 - exact t00002.
 - exact t00010.
 - exact t00012.
 - exact t00020.
 - exact t00021.
 - exact t10001.
 - exact t10002.
 - exact t10010.
 - exact t10012.
 - exact t10020.
 - exact t10021.
 - exact t01001.
 - exact t01002.
 - exact t01010.
 - exact t01012.
 - exact t01020.
 - exact t01021.
 - exact t11001.
 - exact t11002.
 - exact t11010.
 - exact t11012.
 - exact t11020.
 - exact t11021.
 - exact t00101.
 - exact t00102.
 - exact t00110.
 - exact t00112.
 - exact t00120.
 - exact t00121.
 - exact t10101.
 - exact t10102.
 - exact t10110.
 - exact t10112.
 - exact t10120.
 - exact t10121.
 - exact t01101.
 - exact t01102.
 - exact t01110.
 - exact t01112.
 - exact t01120.
 - exact t01121.
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - first [discriminate p|discriminate q|discriminate u].
 - exact t00001.
Defined.
Local Definition enumF : F<~>flag_triangle P.
Proof. refine (equiv_adjointify includeF selectF _ _).
 - intros [x [p [q u]]]. destruct x as [[]|[]]; first [apply path_sigma_hprop;reflexivity | discriminate p | discriminate q | discriminate u].
 - intros []; reflexivity. Defined.
Local Definition cells_chart `{Univalence}:cap=P.
Proof. refine (SignedFlags.presentation_path cap P enumV enumE enumF _ _ _ _ _ _).1. all:try (intros [];apply path_sigma_hprop;reflexivity). apply hset_decpaths. intros x y. destruct x,y; first [left;reflexivity|right;discriminate]. Defined.
Definition closed_cap_contract `{Univalence}:Contr (flag_realization (flag_subcomplex full_presentation closed_vertex)) := transport (fun T=>Contr (flag_realization T)) cells_chart cap_contract.
End FaceMinus.
