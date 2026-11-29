From HoTT Require Import Basics Types Truncations HFiber.
From HoTT.Colimits Require Import Coeq.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells FlagDisk FlagSubcomplex Hemisphere StarTable VertexLinks VertexStarDisks StarSymmetry.
Require ColoredCaps.
Local Open Scope path_scope.
Module StarCharts.
Module L:=VertexLinks.VertexLinks.
Module N:=StarTable.StarTable.
Module C:=ColoredCaps.ColoredCaps.
Local Notation F:=full_presentation.
Module Corner.
Local Notation lab:=(N.label V_v01).
Inductive node:= n0 | n1 | n2 | n3 | n4 | n5 | n6 | n7.
Inductive arc:= b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7.
Local Definition src (z:arc):node := match z with | b0 => n1
| b1 => n1
| b2 => n3
| b3 => n3
| b4 => n5
| b5 => n5
| b6 => n7
| b7 => n7 end.
Local Definition tgt (z:arc):node := match z with | b0 => n0
| b1 => n2
| b2 => n2
| b3 => n4
| b4 => n4
| b5 => n6
| b6 => n6
| b7 => n0 end.
Local Definition graph:=Coeq src tgt.
Local Definition pt (n:node):graph:=coeq n.
Local Definition edge (b:arc):pt (src b)=pt (tgt b):=cglue b.
Local Definition tree (n:node):pt n0=pt n := match n with | n0 => 1
| n1 => (edge b0)^
| n2 => (edge b0)^ @ (edge b1)
| n3 => (edge b0)^ @ (edge b1) @ (edge b2)^
| n4 => (edge b0)^ @ (edge b1) @ (edge b2)^ @ (edge b3)
| n5 => (edge b0)^ @ (edge b1) @ (edge b2)^ @ (edge b3) @ (edge b4)^
| n6 => (edge b0)^ @ (edge b1) @ (edge b2)^ @ (edge b3) @ (edge b4)^ @ (edge b5)
| n7 => (edge b0)^ @ (edge b1) @ (edge b2)^ @ (edge b3) @ (edge b4)^ @ (edge b5) @ (edge b6)^ end.
Local Definition tour:=tree n7 @ edge b7.
Local Definition expand:=Circle_rec graph (pt n0) tour.
Local Definition weight (b:arc):base=base:=match b with b7=>loop|_=>1 end.
Local Definition collapse:=Coeq_rec (f:=src) (g:=tgt) Circle (fun _=>base) weight.
Local Definition polygon:Circle<~>graph.
Proof. refine (equiv_adjointify expand collapse _ _).
 - refine (Coeq_ind (fun y=>expand(collapse y)=y) tree _). intro a.
   rewrite transport_paths_FlFr,concat_pp_p. apply moveR_Vp.
   rewrite ap_idmap,ap_compose. unfold collapse. rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight a).
   destruct a; cbn [weight tree tgt src]; try rewrite ap_1;try rewrite concat_1p;try rewrite concat_1p.
   + apply concat_Vp.
   + reflexivity.
   + apply concat_pp_V || hott_simpl.
   + reflexivity.
   + apply concat_pp_V || hott_simpl.
   + reflexivity.
   + apply concat_pp_V || hott_simpl.
   + unfold expand. rewrite Circle_rec_beta_loop. symmetry. apply concat_p1.
 - snapply Circle_ind. 1: reflexivity.
   transport_paths FlFr. apply equiv_p1_1q. rewrite ap_idmap,ap_compose. unfold expand.
   rewrite Circle_rec_beta_loop. unfold tour. cbn [tree]. unfold edge,collapse.
   rewrite !ap_pp; repeat rewrite ap_V; rewrite !(Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight _).
   cbn [weight]. hott_simpl. try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b0). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b1). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b2). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b3). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b4). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b5). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b6). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b7). cbn [weight]. hott_simpl.
Defined.
Local Definition node_in (z:node):C.zero lab := match z with | n0 => (V_f100;1)
| n1 => (V_e210;1)
| n2 => (V_f101;1)
| n3 => (V_e111;1)
| n4 => (V_f111;1)
| n5 => (V_e211;1)
| n6 => (V_f110;1)
| n7 => (V_e110;1) end.
Local Definition node_out (z:C.zero lab):node.
Proof. destruct z as [[] q];[discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact n7|exact n3|discriminate q|discriminate q|exact n1|exact n5|discriminate q|exact n0|discriminate q|exact n6|discriminate q|exact n2|discriminate q|exact n4]. Defined.
Local Definition node_equiv:node<~>C.zero lab.
Proof. refine (equiv_adjointify node_in node_out _ _).
 - intros [[] q]; first [discriminate q|apply path_sigma_hprop;reflexivity].
 - intros [];reflexivity.
Defined.
Local Definition arc_in (z:arc):C.zero (C.elab F lab) := match z with | b0 => (E_b1002;1)
| b1 => (E_b1012;1)
| b2 => (E_b1011;1)
| b3 => (E_b1111;1)
| b4 => (E_b1112;1)
| b5 => (E_b1102;1)
| b6 => (E_b1101;1)
| b7 => (E_b1001;1) end.
Local Definition arc_out (z:C.zero (C.elab F lab)):arc.
Proof. destruct z as [[] q];[discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact b7|discriminate q|exact b0|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact b6|discriminate q|exact b5|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact b2|discriminate q|exact b1|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact b3|discriminate q|exact b4|discriminate q]. Defined.
Local Definition arc_equiv:arc<~>C.zero (C.elab F lab).
Proof. refine (equiv_adjointify arc_in arc_out _ _).
 - intros [[] q]; first [discriminate q|apply path_sigma_hprop;reflexivity].
 - intros [];reflexivity.
Defined.

Local Definition equatorial `{Funext} (k:L.edge_fit F lab):Circle<~>C.equator F lab k.
Proof. refine (_ oE polygon). refine (equiv_functor_coeq' (f:=src) (g:=tgt) (f':=C.vl F lab) (g':=C.vr F lab k) arc_equiv node_equiv _ _); intros []; apply path_sigma_hprop; reflexivity. Defined.
Definition certificate `{Univalence}:L.star_at F V_v01.
Proof.
 apply (L.star_witness F V_v01 lab (N.code _)).
 split; [apply N.edge_ok|]. split;[apply N.face_ok|]. split.
 - intros []; [refine (transport (fun f=>Contr (flag_realization (flag_subcomplex F f))) _ CornerPlus.closed_cap_contract)|refine (transport (fun f=>Contr (flag_realization (flag_subcomplex F f))) _ CornerMinus.closed_cap_contract)];apply path_forall;intros [];reflexivity.
 - intro k. exact (tr (equatorial k)).
Defined.
End Corner.
Module Middle.
Local Notation lab:=(N.label V_e011).
Inductive node:= n0 | n1 | n2 | n3.
Inductive arc:= b0 | b1 | b2 | b3.
Local Definition src (z:arc):node := match z with | b0 => n1
| b1 => n1
| b2 => n3
| b3 => n3 end.
Local Definition tgt (z:arc):node := match z with | b0 => n0
| b1 => n2
| b2 => n2
| b3 => n0 end.
Local Definition graph:=Coeq src tgt.
Local Definition pt (n:node):graph:=coeq n.
Local Definition edge (b:arc):pt (src b)=pt (tgt b):=cglue b.
Local Definition tree (n:node):pt n0=pt n := match n with | n0 => 1
| n1 => (edge b0)^
| n2 => (edge b0)^ @ (edge b1)
| n3 => (edge b0)^ @ (edge b1) @ (edge b2)^ end.
Local Definition tour:=tree n3 @ edge b3.
Local Definition expand:=Circle_rec graph (pt n0) tour.
Local Definition weight (b:arc):base=base:=match b with b3=>loop|_=>1 end.
Local Definition collapse:=Coeq_rec (f:=src) (g:=tgt) Circle (fun _=>base) weight.
Local Definition polygon:Circle<~>graph.
Proof. refine (equiv_adjointify expand collapse _ _).
 - refine (Coeq_ind (fun y=>expand(collapse y)=y) tree _). intro a.
   rewrite transport_paths_FlFr,concat_pp_p. apply moveR_Vp.
   rewrite ap_idmap,ap_compose. unfold collapse. rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight a).
   destruct a; cbn [weight tree tgt src]; try rewrite ap_1;try rewrite concat_1p;try rewrite concat_1p.
   + apply concat_Vp.
   + reflexivity.
   + apply concat_pp_V || hott_simpl.
   + unfold expand. rewrite Circle_rec_beta_loop. symmetry. apply concat_p1.
 - snapply Circle_ind. 1: reflexivity.
   transport_paths FlFr. apply equiv_p1_1q. rewrite ap_idmap,ap_compose. unfold expand.
   rewrite Circle_rec_beta_loop. unfold tour. cbn [tree]. unfold edge,collapse.
   rewrite !ap_pp; repeat rewrite ap_V; rewrite !(Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight _).
   cbn [weight]. hott_simpl. try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b0). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b1). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b2). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b3). cbn [weight]. hott_simpl.
Defined.
Local Definition node_in (z:node):C.zero lab := match z with | n0 => (V_f011;1)
| n1 => (V_v21;1)
| n2 => (V_f111;1)
| n3 => (V_v11;1) end.
Local Definition node_out (z:C.zero lab):node.
Proof. destruct z as [[] q];[discriminate q|discriminate q|discriminate q|exact n3|discriminate q|exact n1|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact n0|exact n2]. Defined.
Local Definition node_equiv:node<~>C.zero lab.
Proof. refine (equiv_adjointify node_in node_out _ _).
 - intros [[] q]; first [discriminate q|apply path_sigma_hprop;reflexivity].
 - intros [];reflexivity.
Defined.
Local Definition arc_in (z:arc):C.zero (C.elab F lab) := match z with | b0 => (E_c0112;1)
| b1 => (E_c1112;1)
| b2 => (E_c1111;1)
| b3 => (E_c0111;1) end.
Local Definition arc_out (z:C.zero (C.elab F lab)):arc.
Proof. destruct z as [[] q];[discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact b3|discriminate q|exact b0|discriminate q|discriminate q|discriminate q|exact b2|discriminate q|exact b1]. Defined.
Local Definition arc_equiv:arc<~>C.zero (C.elab F lab).
Proof. refine (equiv_adjointify arc_in arc_out _ _).
 - intros [[] q]; first [discriminate q|apply path_sigma_hprop;reflexivity].
 - intros [];reflexivity.
Defined.

Local Definition equatorial `{Funext} (k:L.edge_fit F lab):Circle<~>C.equator F lab k.
Proof. refine (_ oE polygon). refine (equiv_functor_coeq' (f:=src) (g:=tgt) (f':=C.vl F lab) (g':=C.vr F lab k) arc_equiv node_equiv _ _); intros []; apply path_sigma_hprop; reflexivity. Defined.
Definition certificate `{Univalence}:L.star_at F V_e011.
Proof.
 apply (L.star_witness F V_e011 lab (N.code _)).
 split; [apply N.edge_ok|]. split;[apply N.face_ok|]. split.
 - intros []; [refine (transport (fun f=>Contr (flag_realization (flag_subcomplex F f))) _ MiddlePlus.closed_cap_contract)|refine (transport (fun f=>Contr (flag_realization (flag_subcomplex F f))) _ MiddleMinus.closed_cap_contract)];apply path_forall;intros [];reflexivity.
 - intro k. exact (tr (equatorial k)).
Defined.
End Middle.
Module Face.
Local Notation lab:=(N.label V_f111).
Inductive node:= n0 | n1 | n2 | n3 | n4 | n5.
Inductive arc:= b0 | b1 | b2 | b3 | b4 | b5.
Local Definition src (z:arc):node := match z with | b0 => n1
| b1 => n1
| b2 => n3
| b3 => n3
| b4 => n5
| b5 => n5 end.
Local Definition tgt (z:arc):node := match z with | b0 => n0
| b1 => n2
| b2 => n2
| b3 => n4
| b4 => n4
| b5 => n0 end.
Local Definition graph:=Coeq src tgt.
Local Definition pt (n:node):graph:=coeq n.
Local Definition edge (b:arc):pt (src b)=pt (tgt b):=cglue b.
Local Definition tree (n:node):pt n0=pt n := match n with | n0 => 1
| n1 => (edge b0)^
| n2 => (edge b0)^ @ (edge b1)
| n3 => (edge b0)^ @ (edge b1) @ (edge b2)^
| n4 => (edge b0)^ @ (edge b1) @ (edge b2)^ @ (edge b3)
| n5 => (edge b0)^ @ (edge b1) @ (edge b2)^ @ (edge b3) @ (edge b4)^ end.
Local Definition tour:=tree n5 @ edge b5.
Local Definition expand:=Circle_rec graph (pt n0) tour.
Local Definition weight (b:arc):base=base:=match b with b5=>loop|_=>1 end.
Local Definition collapse:=Coeq_rec (f:=src) (g:=tgt) Circle (fun _=>base) weight.
Local Definition polygon:Circle<~>graph.
Proof. refine (equiv_adjointify expand collapse _ _).
 - refine (Coeq_ind (fun y=>expand(collapse y)=y) tree _). intro a.
   rewrite transport_paths_FlFr,concat_pp_p. apply moveR_Vp.
   rewrite ap_idmap,ap_compose. unfold collapse. rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight a).
   destruct a; cbn [weight tree tgt src]; try rewrite ap_1;try rewrite concat_1p;try rewrite concat_1p.
   + apply concat_Vp.
   + reflexivity.
   + apply concat_pp_V || hott_simpl.
   + reflexivity.
   + apply concat_pp_V || hott_simpl.
   + unfold expand. rewrite Circle_rec_beta_loop. symmetry. apply concat_p1.
 - snapply Circle_ind. 1: reflexivity.
   transport_paths FlFr. apply equiv_p1_1q. rewrite ap_idmap,ap_compose. unfold expand.
   rewrite Circle_rec_beta_loop. unfold tour. cbn [tree]. unfold edge,collapse.
   rewrite !ap_pp; repeat rewrite ap_V; rewrite !(Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight _).
   cbn [weight]. hott_simpl. try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b0). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b1). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b2). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b3). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b4). try rewrite (Coeq_rec_beta_cglue (f:=src) (g:=tgt) Circle (fun _=>base) weight b5). cbn [weight]. hott_simpl.
Defined.
Local Definition node_in (z:node):C.zero lab := match z with | n0 => (V_e011;1)
| n1 => (V_v21;1)
| n2 => (V_e111;1)
| n3 => (V_v01;1)
| n4 => (V_e211;1)
| n5 => (V_v11;1) end.
Local Definition node_out (z:C.zero lab):node.
Proof. destruct z as [[] q];[discriminate q|exact n3|discriminate q|exact n5|discriminate q|exact n1|discriminate q|discriminate q|discriminate q|exact n0|discriminate q|discriminate q|discriminate q|exact n2|discriminate q|discriminate q|discriminate q|exact n4|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q]. Defined.
Local Definition node_equiv:node<~>C.zero lab.
Proof. refine (equiv_adjointify node_in node_out _ _).
 - intros [[] q]; first [discriminate q|apply path_sigma_hprop;reflexivity].
 - intros [];reflexivity.
Defined.
Local Definition arc_in (z:arc):C.zero (C.elab F lab) := match z with | b0 => (E_a0112;1)
| b1 => (E_a1112;1)
| b2 => (E_a1110;1)
| b3 => (E_a2110;1)
| b4 => (E_a2111;1)
| b5 => (E_a0111;1) end.
Local Definition arc_out (z:C.zero (C.elab F lab)):arc.
Proof. destruct z as [[] q];[discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact b5|exact b0|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact b2|exact b1|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|exact b3|exact b4|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q|discriminate q]. Defined.
Local Definition arc_equiv:arc<~>C.zero (C.elab F lab).
Proof. refine (equiv_adjointify arc_in arc_out _ _).
 - intros [[] q]; first [discriminate q|apply path_sigma_hprop;reflexivity].
 - intros [];reflexivity.
Defined.

Local Definition equatorial `{Funext} (k:L.edge_fit F lab):Circle<~>C.equator F lab k.
Proof. refine (_ oE polygon). refine (equiv_functor_coeq' (f:=src) (g:=tgt) (f':=C.vl F lab) (g':=C.vr F lab k) arc_equiv node_equiv _ _); intros []; apply path_sigma_hprop; reflexivity. Defined.
Definition certificate `{Univalence}:L.star_at F V_f111.
Proof.
 apply (L.star_witness F V_f111 lab (N.code _)).
 split; [apply N.edge_ok|]. split;[apply N.face_ok|]. split.
 - intros []; [refine (transport (fun f=>Contr (flag_realization (flag_subcomplex F f))) _ FacePlus.closed_cap_contract)|refine (transport (fun f=>Contr (flag_realization (flag_subcomplex F f))) _ FaceMinus.closed_cap_contract)];apply path_forall;intros [];reflexivity.
 - intro k. exact (tr (equatorial k)).
Defined.
End Face.
Definition all_stars `{Univalence}:forall v,L.star_at F v:=StarSymmetry.StarSymmetry.induction L.star_at Corner.certificate Middle.certificate Face.certificate.
End StarCharts.
