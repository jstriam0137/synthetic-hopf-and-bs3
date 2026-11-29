From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join Suspension HSpace HSpaceS1.
From HoTT.Spaces Require Import Spheres Circle.
From HoTT.Cubical Require Import DPath.
Require Import ProjectivePlane.
Require HopfStage WindingClutch CDProjectiveRotations CDProjectiveHopfWeyl.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module CDEulerCoordinates.
Local Notation C:=(psphere@{Set} 1).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation O2:=two_point_origin.
Local Notation m:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Section Coordinates.
Context `{Univalence}.
Local Definition read : Q->C := functor_susp Bool_to_S0 o join_to_susp Bool.
Local Definition read_edge (i k:Bool) :
  ap read (jglue i k)=(if i as b return read(joinl b)=read(joinr k)
    then merid (Bool_to_S0 k) else 1).
Proof.
  refine (ap_compose (join_to_susp Bool) (functor_susp Bool_to_S0) _ @ _).
  unfold join_to_susp. rewrite Join_rec_beta_jglue. destruct i.
  - apply functor_susp_beta_merid.
  - reflexivity.
Defined.
Let origin (c:C):Q:=CDProjectiveRotations.CDProjectiveRotations.rotate O2 c (joinl true).
Local Definition orbit_origin : read o origin == bar.
Proof.
  srapply Sph1_ind; [reflexivity|].
  refine (@transport_paths_FlFr _ _ (read o origin) bar _ _ HopfStage.circle_generator 1 @ _).
  apply moveR_Vp_p_inv, equiv_p1_1q.
  refine (ap_compose origin read HopfStage.circle_generator @ _ @ (HopfStage.conjugate_generator)^).
  unfold HopfStage.circle_generator,origin. rewrite ap_pp,ap_V.
  unfold CDProjectiveRotations.CDProjectiveRotations.rotate. rewrite !Susp_rec_beta_merid,inv_V.
  let f:=type of CDProjectiveRotations.CDProjectiveRotations.origin_flip in lazymatch f with ?u=negb =>
    change (ap read ((zigzag (u true) true (u true))^ @ zigzag (u true) true true)
     =(merid North @ (merid South)^)^) end.
  unfold zigzag. rewrite CDProjectiveRotations.CDProjectiveRotations.origin_flip.
  rewrite ap_pp,!ap_V, !ap_pp,!ap_V,!read_edge. cbn. hott_simpl.
  rewrite inv_pp,inv_V. reflexivity.
Defined.
Definition rotation_coordinate (c:C)(z:Q) :
  read (CDProjectiveRotations.CDProjectiveRotations.rotate O2 c z)=m (bar c) (read z).
Proof.
  revert c z.
  simple refine (@wedge_incl_elim _ (-1) (-1) C North (isconnected_sn (-1))
    Q (joinl true) _ (fun c z=>read (CDProjectiveRotations.CDProjectiveRotations.rotate O2 c z)=m (bar c) (read z))
    _ _ _ _).
  - exact (isconnected_equiv' (Tr 0) Circle PlaneCofiber.to_square _).
  - intro z. exact (leftidentity_s1 (read z))^.
  - intro c. exact (orbit_origin c @ (rightidentity_s1 (bar c))^).
  - reflexivity.
Defined.

Let read2 : Join Bool Q->Susp C := functor_susp read o join_to_susp Q.
Local Definition read2_edge (i:Bool)(z:Q) :
  ap read2 (jglue i z)=(if i as b return read2(joinl b)=read2(joinr z)
    then merid (read z) else 1).
Proof.
  refine (ap_compose (join_to_susp Q) (functor_susp read) _ @ _).
  unfold join_to_susp. rewrite Join_rec_beta_jglue. destruct i.
  - apply functor_susp_beta_merid.
  - reflexivity.
Defined.
Let axial (c:C):=functor_susp (m (bar (m c c))).
Local Opaque CDProjectiveRotations.CDProjectiveRotations.rotate.
Local Definition read2_nat (f:Q->Q)(g:C->C)(h:forall z,read (f z)=g (read z))(z:Join Bool Q):
  read2 (functor_join idmap f z)=functor_susp g (read2 z).
Proof.
  revert z. snapply Join_ind_FFlFFr.
  - intros []; reflexivity.
  - reflexivity.
  - intros [] z; cbn beta iota; rewrite functor_join_beta_jglue,!read2_edge; [|reflexivity].
    rewrite concat_p1,concat_1p,functor_susp_beta_merid. exact (ap merid (h z)).
Defined.
Definition euler_real (c:C)(z:Join Bool Q):
  read2 (CDProjectiveRotations.CDProjectiveRotations.euler O2 (joinl c) z)=axial c (read2 z) :=
  read2_nat _ _ (rotation_coordinate (m c c)) z.
Let ra (u:C):IsEquiv (fun c=>m c u):=isequiv_hspace_right_op u.
Let ratio:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.angle C C m ra.
Let draw:=CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture C C m ra.
Let prod:=@hspace_op (pjoin C C) HopfStage.join_circle_hspace.
Local Definition left_ratio (a u v:C):
  ratio (m a u) (m (bar a) v)=m (bar (m a a)) (ratio u v).
Proof.
  pose (t:=fun w:C=>Build_Equiv C C (fun c=>m c w) (ra w)).
  apply (equiv_inj (t (m a u))).
  refine (eisretr (t (m a u)) (m (bar a) v) @ _).
  symmetry. change (m (m (bar (m a a)) (ratio u v)) (m a u)=m (bar a) v).
  rewrite CDProjectiveRotations.CDProjectiveRotations.interchange. refine (ap011 m _ (eisretr (t u) v)).
  refine (ap (fun s=>m s a) (HopfStage.complex_conj_distr a a) @ _).
  refine ((associative_sgop_s1 (bar a) (bar a) a)^ @ _).
  exact (ap (m (bar a)) (HopfStage.complex_left_inverse a) @ rightidentity_s1 _).
Defined.
Definition cd_real (c:C)(x:Join C C):
  draw (prod (joinl c) x)=axial c (draw x).
Proof.
  revert x. snapply Join_ind_FFlFFr; try reflexivity. intros u v.
  change (ap draw (ap (functor_join (m c) (m (bar c))) (jglue u v)) @ 1 =
    1 @ ap (axial c) (ap draw (jglue u v))).
  rewrite functor_join_beta_jglue,concat_p1,concat_1p.
  unfold draw,CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture,axial. rewrite !Join_rec_beta_jglue,functor_susp_beta_merid.
  exact (ap merid (left_ratio c u v)).
Defined.
Local Notation neg:=HopfStage.complex_neg.
Local Definition flip_read (x:Q):
  read (functor_join negb idmap x)=bar (read x) :=
  ap (functor_susp Bool_to_S0) (WindingClutch.join_flip_neg Bool x) @
  (susp_neg_natural Bool_to_S0 (join_to_susp Bool x))^ @
  (susp_neg_stable Empty (read x))^.
Local Definition read2_flip (z:Join Bool Q):
  read2 (functor_join negb idmap z)=susp_neg C (read2 z) :=
  ap (functor_susp read) (WindingClutch.join_flip_neg Q z) @
  (susp_neg_natural read (join_to_susp Q z))^.
Let reflected:=susp_neg C o functor_susp bar.
Local Definition read_X (z:Join Bool Q):
  read2 (functor_join negb (functor_join negb idmap) z)=reflected (read2 z).
Proof.
  refine (ap read2 (functor_join_compose idmap (functor_join negb idmap) negb idmap z) @ _).
  exact (read2_flip _ @ ap (susp_neg C) (read2_nat _ _ flip_read z)).
Defined.
Definition euler_imaginary (b:C)(z:Join Bool Q):
  read2 (CDProjectiveRotations.CDProjectiveRotations.euler O2 (joinr b) z)=axial (bar b) (reflected (read2 z)).
Proof.
  refine (read2_nat _ _ (rotation_coordinate (m (bar b) (bar b))) _ @ _).
  apply (ap (axial (bar b))).
  let f:=type of CDProjectiveRotations.CDProjectiveRotations.origin_flip in lazymatch f with ?u=negb =>
    change (read2 (functor_join u (functor_join u idmap) z)=reflected (read2 z)) end.
  refine (ap (fun f:Bool->Bool=>read2 (functor_join f (functor_join f idmap) z))
    CDProjectiveRotations.CDProjectiveRotations.origin_flip @ read_X z).
Defined.
Local Definition ratio_opposite (u v:C):ratio v u=bar (ratio u v).
Proof.
  pose (t:=fun w:C=>Build_Equiv C C (fun c=>m c w) (ra w)). apply (equiv_inj (t v)).
  refine (eisretr (t v) u @ _).
  pose (r:=ratio u v). change (u=m (bar r) v).
  refine (_ @ ap (m (bar r)) (eisretr (t u) v)).
  refine ((leftidentity_s1 u)^ @ _).
  exact ((ap (fun w=>m w u) (HopfStage.complex_left_inverse r))^ @
    (associative_sgop_s1 (bar r) r u)^).
Defined.
Local Definition imaginary_ratio (b u v:C) :
  ratio (m (neg v) (bar b)) (m u b)=m (bar (m (bar b) (bar b))) (bar (ratio u v)).
Proof.
  refine (ap011 ratio (ap (fun c=>m c (bar b)) (HopfStage.complex_neg_id v) @
       commutative_sgop_s1 v (bar b)) (commutative_sgop_s1 u b @
       ap (fun s=>m s u) (CDProjectiveRotations.CDProjectiveRotations.bar_involution b)^) @ _).
  exact (left_ratio (bar b) v u @ ap (m _) (ratio_opposite u v)).
Defined.
Definition cd_imaginary (b:C)(x:Join C C):
  draw (prod (joinr b) x)=axial (bar b) (reflected (draw x)).
Proof.
  revert x. snapply Join_ind_FlFr; try reflexivity. intros u v. apply equiv_p1_1q.
  pose (f:=fun c:C=>m c b). pose (g:=fun d:C=>m (neg d) (bar b)).
  refine (ap_compose (CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.W.reverse f g) draw (jglue u v) @ _).
  rewrite CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.W.edge,ap_V. unfold draw,CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture. rewrite Join_rec_beta_jglue.
  refine (ap (fun c=>(merid c)^) (imaginary_ratio b u v) @ _).
  refine (_ @ (ap_compose (CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture C C m ra) (axial (bar b) o reflected) (jglue u v))^).
  unfold CDProjectiveHopfWeyl.CDProjectiveHopfWeyl.picture. rewrite Join_rec_beta_jglue. unfold reflected.
  rewrite (ap_compose (susp_neg C o functor_susp bar) (axial (bar b))),
    (ap_compose (functor_susp bar) (susp_neg C)), functor_susp_beta_merid.
  unfold susp_neg. rewrite Susp_rec_beta_merid, ap_V. unfold axial.
  rewrite functor_susp_beta_merid. reflexivity.
Defined.
End Coordinates.
End CDEulerCoordinates.
