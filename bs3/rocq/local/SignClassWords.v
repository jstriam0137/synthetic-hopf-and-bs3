Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Truncations Pointed.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import ClassifyingSpace.
From HoTT.WildCat Require Import Core.
Require Import ClassExtensionData ClassWordWitness ExtensionWords PulledWordWitness
 BasedDoubleAction CyclicCoefficientParameter.
Require SignRelatorValues DicyclicClassDetection OctahedralAbelianization.
Local Open Scope mc_mult_scope.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module SignClassWords.
Module J:=ClassWordWitness.ClassWordWitness.
Module P:=PulledWordWitness.PulledWordWitness.
Module L:=J.L.
Module W:=J.W.
Module E:=J.E.
Module C:=OctahedralAbelianization.OctahedralAbelianization.
Module R:=C.R.
Module D:=DicyclicClassDetection.DicyclicClassDetection.
Module V:=SignRelatorValues.SignRelatorValues.
Definition one_word (w:W.word):Unit->W.word:=fun _=>w.
Definition two_words (b:Bool):W.word:=if b then W.axial_conjugate else W.axial_fourth.
Definition choose {T:Type}(e d:T)(b:Bool):T:=if b then e else d.
Definition carry_unit {T:Type}{x y:T}(p:x=y):carry_second p 1=1.
Proof. destruct p. reflexivity. Defined.
Definition carry_inv {T:Type}{x y:T}(p:x=y)(k:second_loops x):carry_second p k^=(carry_second p k)^.
Proof. destruct p. reflexivity. Defined.
Definition carry_mul {T:Type}{x y:T}(p:x=y)(h k:second_loops x):carry_second p (h@k)=carry_second p h @ carry_second p k.
Proof. destruct p. reflexivity. Defined.
Section Lift.
Context `{Univalence}(Y:pType)(ty:IsTrunc 2 Y)(cy:IsConnected (Tr 1) Y)
 (f:pClassifyingSpace R.sign_group->*Y).
Let e:=E.bundle R.sign_group Y ty f.
Context (s:total e)(ps:proj e s=false)(k:coeff e)(sq:@sg_op (total e) _ s s=vert e k).
Let b:=point_eq f.
Let v:=carry_second b k.
Let unit:=@mon_unit (total e) _.
Let pu:=grp_homo_unit (proj e).
Let singleton:=one_word (W.square W.first).
Let pair0:=@L.Build_lifts _ e false true s unit ps pu.
Definition sign:J.witness R.sign_group false true singleton Y ty (tr (pointed_fun f)) (fun _=>v).
Proof. apply tr. exists f. split. 1:reflexivity. exists pair0. intro i. exact (k;(sq,idpath)). Defined.
Let binary:=one_word W.binary.
Let gp:=C.global_character.
Let gmap:=fmap pClassifyingSpace gp.
Let bin:=@L.Build_lifts _ e (gp BinaryOctahedral.BinaryOctahedral.a)(gp BinaryOctahedral.BinaryOctahedral.c) s unit ps pu.
Definition global:J.witness BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.c binary Y ty (tr (f o gmap)) (fun _=>v^).
Proof.
 pose (t:=@P.pulled _ _ _ gp BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.c _ binary (fun _=>idpath)
  Y ty cy f bin (fun _=>inv k) (fun _=>V.binary (vert e) s k sq)).
 exact (transport (J.witness BinaryOctahedral.BinaryOctahedral.group BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.c binary Y ty _)
  (path_forall _ _ (fun _=>carry_inv b k)) t).
Defined.
Let ax:=D.P.axial.
Let ed:=D.P.edge_q.
Local Definition relations (i:Bool):W.value ax ed (two_words i)=mon_unit.
Proof. destruct i; apply path_sigma_hprop; reflexivity. Defined.
Let j:=R.axial_character.
Let jmap:=fmap pClassifyingSpace j.
Let axial_lifts:=@L.Build_lifts _ e (j ax)(j ed) unit s pu ps.
Local Definition left_values (i:Bool):L.has axial_lifts (two_words i)(choose mon_unit k i).
Proof. destruct i. 1:exact (V.axial_e (vert e) s). exact (V.axial_d (vert e) s k sq). Defined.
Local Opaque J.witness R.axial_character W.value.
Let axis_rep:ClassifyingSpace BinaryOctahedral.BinaryOctahedral.q16->Y:=f o jmap.
Let axis_class:Tr 0 (ClassifyingSpace BinaryOctahedral.BinaryOctahedral.q16->Y):=tr axis_rep.
Let axis_values:Bool->second_loops(point Y):=@choose (second_loops(point Y)) (idpath _) v.
Local Opaque BinaryOctahedral.BinaryOctahedral.q16 BinaryOctahedral.BinaryOctahedral.multiply BinaryOctahedral.BinaryOctahedral.inverse BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.u D.P.axial D.P.edge_q.
Let ax_witness:=@J.witness H BinaryOctahedral.BinaryOctahedral.q16 ax ed Bool two_words Y ty.
Definition axial:ax_witness axis_class axis_values.
Proof.
 pose (t:=P.pulled j ax ed two_words relations Y ty cy f axial_lifts (choose mon_unit k) left_values).
 refine (transport (J.witness BinaryOctahedral.BinaryOctahedral.q16 ax ed two_words Y ty _) (path_forall _ _ _) t).
 intros [|]. 1:exact (carry_unit b). reflexivity.
Defined.
Local Transparent BinaryOctahedral.BinaryOctahedral.q16 BinaryOctahedral.BinaryOctahedral.multiply BinaryOctahedral.BinaryOctahedral.inverse BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.u D.P.axial D.P.edge_q.
Let h:=D.X.global.
Let hmap:=fmap pClassifyingSpace h.
Let both:=@L.Build_lifts _ e (h ax)(h ed) s s ps ps.
Local Definition right_values (i:Bool):L.has both (two_words i)(choose k (inv k) i).
Proof. destruct i. 1:exact (V.global_e (vert e) s k sq). exact (V.global_d (vert e) s k sq). Defined.
Local Opaque BinaryOctahedral.BinaryOctahedral.q16 BinaryOctahedral.BinaryOctahedral.multiply BinaryOctahedral.BinaryOctahedral.inverse BinaryOctahedral.BinaryOctahedral.a BinaryOctahedral.BinaryOctahedral.u D.P.axial D.P.edge_q.
Let parity_rep:ClassifyingSpace BinaryOctahedral.BinaryOctahedral.q16->Y:=f o hmap.
Let parity_class:Tr 0 (ClassifyingSpace BinaryOctahedral.BinaryOctahedral.q16->Y):=tr parity_rep.
Definition parity:ax_witness parity_class (choose v v^).
Proof.
 pose (t:=P.pulled h ax ed two_words relations Y ty cy f both (choose k (inv k)) right_values).
 refine (transport (J.witness BinaryOctahedral.BinaryOctahedral.q16 ax ed two_words Y ty _) (path_forall _ _ _) t).
 intros [|]. 1:reflexivity. exact (carry_inv b k).
Defined.
End Lift.
End SignClassWords.
