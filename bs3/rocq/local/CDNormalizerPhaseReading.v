From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy Require Import Join Suspension HSpace HSpaceS1.
From HoTT.Spaces Require Import Spheres.
From Octonionic Require Import BRImaginaryActions BRDiamond QuaternionicImaginaroid.
Require CDProjectiveHopfWeyl CDProjectiveRotations CDEulerCoordinates HopfStage QuaternionicTorsor.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerPhaseReading.
Module P:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.
Module R:=CDProjectiveRotations.CDProjectiveRotations.
Local Notation C:=(Sphere@{Set} 1).
Local Notation J:=(Join@{Set Set Set} C C).
Local Notation m:=sgop_s1.
Local Notation j:=HopfStage.complex_conj.
Local Notation n:=HopfStage.complex_neg.
Section Phases.
Context `{Univalence}.
Let ra (u:C):IsEquiv (fun c=>m c u):=isequiv_hspace_right_op u.
Let ratio:=P.angle C C m ra.
Let picture:=P.picture C C m ra.
Definition outer (a b:C):=m a (j b).
Definition inner (a b:C):=m a b.
Local Definition conjugate_product (u v:C):j (m u v)=m (j v) (j u) :=
  HopfStage.complex_conj_distr u v.
Local Definition conjugate_twice (u:C):j (j u)=u := R.bar_involution u.
Local Definition ratio_word (u v:C):ratio u v=m v (j u).
Proof.
  pose (r:=Build_Equiv _ _ (fun x=>m x u) (ra u)). apply (equiv_inj r).
  refine (eisretr r v @ _). symmetry.
  exact ((associative_sgop_s1 v (j u) u)^ @ ap (m v) (HopfStage.complex_left_inverse u) @ rightidentity_s1 v).
Defined.
Local Definition swap (u v w:C):m u (m v w)=m v (m u w) :=
  associative_sgop_s1 _ _ _ @ ap (fun c=>m c w) (commutative_sgop_s1 _ _) @ (associative_sgop_s1 _ _ _)^.
Local Ltac extract x word :=
  lazymatch word with
  | m x ?y => constr:(idpath (m x y))
  | m ?y x => constr:(commutative_sgop_s1 y x)
  | m ?y ?z => let h:=extract x z in let ty:=type of h in
    lazymatch ty with _=m _ ?w => constr:(ap (m y) h @ swap y x w) end
  end.
Local Ltac permute := first [reflexivity|lazymatch goal with
  | |- ?w=m ?a ?rest => let h:=extract a w in refine (h @ _); apply (ap (m a)); permute end].
Local Ltac sort_phases := repeat rewrite <- associative_sgop_s1; permute.

Definition index_read (a b c d:C):
  phase_parameter circle_imaginaroid a b c d=m (j (inner a b)) (ratio c d).
Proof.
  change (m (m (m (j c) (j a)) d) (j b)=m (j (m a b)) (ratio c d)).
  rewrite ratio_word,conjugate_product. sort_phases.
Defined.
Definition longitude_read (a b c x y:C):
  ratio (first_phase_equiv a c x) (second_phase_equiv b c y)=m (j (outer a b)) (ratio (n x) y).
Proof.
  change (ratio (m a (m c (n x))) (m c (m y b))=m (j (m a (j b))) (ratio (n x) y)).
  rewrite !ratio_word,!conjugate_product,conjugate_twice.
  refine (_ @ (leftidentity_s1 _) ).
  refine (_ @ ap (fun t=>m t (m (m b (j a)) (m y (j (n x))))) (HopfStage.complex_left_inverse c)).
  sort_phases.
Defined.
Definition painting (a b c:C):picture o functor_join (first_phase_equiv a c) (second_phase_equiv b c)
  == functor_susp (m (j (outer a b))) o (picture o functor_join n (idmap:C->C)).
Proof.
  snapply Join_ind_FlFr; try reflexivity. intros x y. apply equiv_p1_1q.
  rewrite (ap_compose (functor_join (first_phase_equiv a c) (second_phase_equiv b c)) picture),
    (ap_compose (picture o functor_join n (idmap:C->C))), (ap_compose (functor_join n (idmap:C->C)) picture),
    !functor_join_beta_jglue. unfold picture,P.picture. rewrite !Join_rec_beta_jglue,functor_susp_beta_merid.
  exact (ap merid (longitude_read a b c x y)).
Defined.
End Phases.
End CDNormalizerPhaseReading.
