From HoTT Require Import Basics Types HSet.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Algebra.AbGroups Require Import AbelianGroup Z.
From HoTT.Spaces Require Import Int.
From HoTT.Spaces.List Require Import Core.
Require Import TriangleRewriting CentralWordPaths.
Local Open Scope list_scope.
Local Open Scope mc_mult_scope.
Local Open Scope path_scope.

(** Central discrepancies of the binary triangle relations. The three
    integer coordinates record c cubed, (ac) squared divided by z,
    and z squared. Two reductions of the same word prove the relation. *)
Definition defect_group:=grp_prod abgroup_Z (grp_prod abgroup_Z abgroup_Z).
Section Relation.
Context {G:Group}(k:GroupHomomorphism defect_group G)
  (central_image:forall v g,k v*g=g*k v)(a c z:G)
  (a4:(a*a)*(a*a)=z) (c3:(c*c)*c=k (1,(0,0))%int)
  (ac2:(a*c)*(a*c)=k (0,(1,0))%int*z) (zz:z*z=k (0,(0,1))%int)
  (za:z*a=a*z)(zc:z*c=c*z).
Local Notation read:=(run a c z).
Local Notation prefix:=(weight_prefix k central_image a c z).
Local Lemma weight0 (t:G):weighted k (0,(0,0))%int (read [turn,turn,turn,turn] t) (read [central] t).
Proof. apply weight_from_value. apply (weight_id k). cbn [value run letter]. rewrite !grp_unit_r. repeat rewrite grp_assoc in a4. repeat rewrite grp_assoc. exact (a4). Qed.
Local Lemma weight1 (t:G):weighted k (1,(0,0))%int (read [cycle,cycle,cycle] t) (read nil t).
Proof. apply weight_from_value. unfold weighted. cbn [value run letter]. rewrite !grp_unit_r. repeat rewrite grp_assoc in c3. repeat rewrite grp_assoc. exact (c3). Qed.
Local Lemma weight2 (t:G):weighted k (0,(1,0))%int (read [turn,cycle,turn,cycle] t) (read [central] t).
Proof. apply weight_from_value. unfold weighted. cbn [value run letter]. rewrite !grp_unit_r. repeat rewrite grp_assoc in ac2. repeat rewrite grp_assoc. exact (ac2). Qed.
Local Lemma weight3 (t:G):weighted k (0,(0,1))%int (read [central,central] t) (read nil t).
Proof. apply weight_from_value. unfold weighted. cbn [value run letter]. rewrite !grp_unit_r. exact (zz). Qed.
Local Lemma weight4 (t:G):weighted k (0,(0,0))%int (read [central,turn] t) (read [turn,central] t).
Proof. apply weight_from_value. apply (weight_id k). cbn [value run letter]. rewrite !grp_unit_r. exact (za). Qed.
Local Lemma weight5 (t:G):weighted k (0,(0,0))%int (read [central,cycle] t) (read [cycle,central] t).
Proof. apply weight_from_value. apply (weight_id k). cbn [value run letter]. rewrite !grp_unit_r. exact (zc). Qed.
Local Lemma weight6 (t:G):weighted k (0,(0,0))%int (read [turn,back] t) (read nil t).
Proof. apply weight_from_value. apply (weight_id k). cbn [value run letter]. rewrite !grp_unit_r. exact (grp_inv_r a). Qed.
Local Lemma weight7 (t:G):weighted k (0,(0,0))%int (read [back,turn] t) (read nil t).
Proof. apply weight_from_value. apply (weight_id k). cbn [value run letter]. rewrite !grp_unit_r. exact (grp_inv_l a). Qed.
Local Lemma weight8 (t:G):weighted k (0,(0,0))%int (read [cycle,uncycle] t) (read nil t).
Proof. apply weight_from_value. apply (weight_id k). cbn [value run letter]. rewrite !grp_unit_r. exact (grp_inv_r c). Qed.
Local Lemma weight9 (t:G):weighted k (0,(0,0))%int (read [uncycle,cycle] t) (read nil t).
Proof. apply weight_from_value. apply (weight_id k). cbn [value run letter]. rewrite !grp_unit_r. exact (grp_inv_l c). Qed.
Local Lemma weight10 (t:G):weighted k (0,(1,0))%int (read [cycle,turn,cycle,central] t) (read [turn,turn,turn,central] t).
Proof. exact (weight_cat k (weight_inv k (weight_cat k (weight_cat k (weight_cat k (weight0 (read [cycle,turn,cycle] t)) (weight5 (read [turn,cycle] t))) (prefix [cycle] (weight4 (read [cycle] t)))) (prefix [cycle,turn] (weight5 t)))) (prefix [turn,turn,turn] (weight2 t))). Qed.
Local Lemma weight11 (t:G):weighted k (1,(-1,0))%int (read [cycle,cycle,central] t) (read [turn,cycle,turn] t).
Proof. exact (weight_cat k (weight_inv k (weight_cat k (weight_cat k (weight2 (read [cycle,cycle] t)) (weight5 (read [cycle] t))) (prefix [cycle] (weight5 t)))) (prefix [turn,cycle,turn] (weight1 t))). Qed.
Local Lemma weight12 (t:G):weighted k (0,(0,0))%int (read [turn,turn,turn] t) (read [central,back] t).
Proof. exact (weight_cat k (weight_inv k (prefix [turn,turn,turn] (weight6 t))) (weight0 (read [back] t))). Qed.
Local Lemma weight14 (t:G):weighted k (0,(0,0))%int (read [central,back] t) (read [back,central] t).
Proof. exact (weight_cat k (weight_inv k (weight_cat k (weight7 (read [turn,turn,turn] t)) (weight12 t))) (prefix [back] (weight0 t))). Qed.
Local Lemma weight15 (t:G):weighted k (0,(1,0))%int (read [cycle,turn,cycle] t) (read [back,central] t).
Proof. exact (weight_cat k (weight_inv k (weight7 (read [cycle,turn,cycle] t))) (prefix [back] (weight2 t))). Qed.
Local Lemma weight16 (t:G):weighted k (1,(0,0))%int (read [cycle,cycle] t) (read [uncycle] t).
Proof. exact (weight_cat k (weight_inv k (prefix [cycle,cycle] (weight8 t))) (weight1 (read [uncycle] t))). Qed.
Local Lemma weight17 (t:G):weighted k (0,(1,0))%int (read [turn,cycle,turn] t) (read [central,uncycle] t).
Proof. exact (weight_cat k (weight_inv k (prefix [turn,cycle,turn] (weight8 t))) (weight2 (read [uncycle] t))). Qed.
Local Lemma weight20 (t:G):weighted k (0,(1,1))%int (read [turn,cycle,central] t) (read [uncycle,back] t).
Proof. exact (weight_cat k (weight_inv k (weight9 (read [turn,cycle,central] t))) (weight_cat k (weight_cat k (weight_cat k (prefix [uncycle] (weight10 t)) (prefix [uncycle] (weight12 (read [central] t)))) (prefix [uncycle] (weight14 (read [central] t)))) (prefix [uncycle,back] (weight3 t)))). Qed.
Local Lemma weight23 (t:G):weighted k (0,(0,0))%int (read [central,uncycle,turn] t) (read [uncycle,turn,central] t).
Proof. exact (weight_cat k (weight_inv k (weight_cat k (weight11 (read [turn] t)) (weight17 (read [turn] t)))) (weight_cat k (prefix [cycle,cycle] (weight4 t)) (weight16 (read [turn,central] t)))). Qed.
Local Lemma weight25 (t:G):weighted k (0,(0,1))%int (read [turn,turn,central] t) (read [back,back] t).
Proof. exact (weight_cat k (weight_inv k (weight_cat k (weight_cat k (weight0 (read [turn,turn] t)) (weight4 (read [turn] t))) (prefix [turn] (weight4 t)))) (weight_cat k (weight_cat k (weight_cat k (prefix [turn,turn,turn] (weight12 t)) (weight12 (read [central,back] t))) (weight14 (read [central,back] t))) (prefix [back] (weight3 (read [back] t))))). Qed.
Local Lemma weight30 (t:G):weighted k (-1,(0,0))%int (read [uncycle,uncycle] t) (read [cycle] t).
Proof. exact (weight_cat k (weight_inv k (weight16 (read [uncycle] t))) (prefix [cycle] (weight8 t))). Qed.
Local Lemma weight32 (t:G):weighted k (1,(-1,0))%int (read [cycle,back,central] t) (read [uncycle,turn,cycle] t).
Proof. exact (weight_cat k (weight_inv k (prefix [cycle] (weight15 t))) (weight16 (read [turn,cycle] t))). Qed.
Local Lemma weight35 (t:G):weighted k (-1,(2,1))%int (read [turn,uncycle,turn,cycle] t) (read [uncycle,back,back] t).
Proof. exact (weight_cat k (weight_inv k (weight_cat k (weight_cat k (prefix [turn,cycle] (weight12 t)) (prefix [turn,cycle] (weight14 t))) (prefix [turn] (weight32 t)))) (weight_cat k (weight_cat k (weight_cat k (weight17 (read [turn,turn] t)) (weight23 (read [turn] t))) (prefix [uncycle,turn] (weight4 t))) (prefix [uncycle] (weight25 t)))). Qed.
Local Lemma weight37 (t:G):weighted k (0,(-1,-1))%int (read [back,uncycle,back] t) (read [cycle,central] t).
Proof. exact (weight_cat k (weight_inv k (prefix [back] (weight20 t))) (weight7 (read [cycle,central] t))). Qed.
Local Lemma weight42 (t:G):weighted k (0,(1,0))%int (read [cycle,back,back] t) (read [back,uncycle,turn] t).
Proof. exact (weight_cat k (weight_inv k (weight_cat k (weight_cat k (prefix [cycle,turn,cycle] (weight23 t)) (prefix [cycle,turn] (weight8 (read [turn,central] t)))) (prefix [cycle] (weight25 t)))) (weight_cat k (weight_cat k (weight_cat k (weight10 (read [uncycle,turn] t)) (weight12 (read [central,uncycle,turn] t))) (weight14 (read [central,uncycle,turn] t))) (prefix [back] (weight3 (read [uncycle,turn] t))))). Qed.
Local Lemma weight43 (t:G):weighted k (0,(-1,0))%int (read [turn,uncycle,back] t) (read [back,back,cycle] t).
Proof. exact (weight_cat k (weight_inv k (weight_cat k (prefix [turn,turn] (weight5 t)) (prefix [turn] (weight20 t)))) (weight25 (read [cycle] t))). Qed.
Local Lemma weight44 (t:G):weighted k (0,(0,-1))%int (read [back,back,back] t) (read [turn,central] t).
Proof. exact (weight_cat k (weight_inv k (prefix [back] (weight25 t))) (weight7 (read [turn,central] t))). Qed.
Local Lemma weight54 (t:G):weighted k (-2,(2,1))%int (read [turn,uncycle,turn,uncycle] t) (read [uncycle,back,back,cycle] t).
Proof. exact (weight_cat k (weight_inv k (prefix [turn,uncycle,turn] (weight16 t))) (weight35 (read [cycle] t))). Qed.
Local Lemma weight65 (t:G):weighted k (2,(-4,-1))%int (read [uncycle,back,back,cycle,back] t) (read [back,back,cycle,back,cycle] t).
Proof. exact (weight_cat k (weight_inv k (weight54 (read [back] t))) (weight_cat k (prefix [turn,uncycle] (weight43 t)) (weight43 (read [back,cycle] t)))). Qed.
Theorem binary_defect_relation : k (-8,(12,3))%int=mon_unit.
Proof.
 pose (t:=@mon_unit G _).
 exact (weight_loop k (weight_cat k (weight_inv k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (prefix [turn,uncycle,turn] (weight65 t)) (prefix [turn,uncycle] (weight6 (read [back,cycle,back,cycle] t)))) (weight43 (read [cycle,back,cycle] t))) (prefix [back,back] (weight16 (read [back,cycle] t)))) (prefix [back] (weight37 (read [cycle] t)))) (prefix [back,cycle] (weight5 t))) (prefix [back] (weight11 t))) (weight7 (read [cycle,turn] t)))) (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight_cat k (weight54 (read [back,back,cycle,back] t)) (prefix [uncycle,back,back] (weight42 (read [cycle,back] t)))) (prefix [uncycle] (weight44 (read [uncycle,turn,cycle,back] t)))) (prefix [uncycle,turn] (weight23 (read [cycle,back] t)))) (prefix [uncycle,turn,uncycle,turn] (weight5 (read [back] t)))) (prefix [uncycle,turn,uncycle,turn,cycle] (weight14 t))) (prefix [uncycle,turn,uncycle,turn] (weight32 t))) (prefix [uncycle,turn,uncycle] (weight35 t))) (prefix [uncycle,turn] (weight30 (read [back,back] t)))) (prefix [uncycle,turn] (weight42 t))) (prefix [uncycle] (weight6 (read [uncycle,turn] t)))) (weight30 (read [turn] t))))).
Qed.
End Relation.
