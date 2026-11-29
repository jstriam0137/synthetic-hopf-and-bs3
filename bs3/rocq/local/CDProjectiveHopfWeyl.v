From HoTT Require Import Basics Types Pointed HFiber Colimits.Pushout.
From HoTT.Homotopy Require Import Join Suspension HSpace HSpaceS1 Hopf.
From HoTT.Spaces Require Import Spheres.
Require HopfStage TorusHopfCoordinates SuspendedComplexHopf WindingClutch CDNormalizerAction.
Require Import ProjectivePlane.
Require FlagLabelPath CDProjectiveCover CDProjectiveDescent.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDProjectiveHopfWeyl.
Section Clutch.
Context `{Univalence} (C U:Type)(m:C->U->U)(l:forall c,IsEquiv (m c))
  (r:forall u,IsEquiv (fun c=>m c u)).
Let P:=@Build_poDescent _ _ _ (const_tt C) (const_tt C)
  (Unit_ind U) (Unit_ind U) (fun c=>Build_Equiv _ _ (m c) (l c)).
Let flat:=equiv_pod_flatten P.
Let tu (u:U):C <~> U := Build_Equiv _ _ (fun c=>m c u) (r u).
Definition angle (u v:U):= (tu u)^-1 v.
Definition picture : Join U U->Susp C := Join_rec (fun _=>North) (fun _=>South)
  (fun u v=>merid (angle u v)).
Let outer:=ltac:(let t:=eval cbv beta zeta delta [TorusHopfCoordinates.translated_total] in
  (TorusHopfCoordinates.translated_total C U m l r) in
  lazymatch t with (?e oE _) => exact e end).
Let flatten_edge (c:C)(u:U):
  ap (fun z=>pr1(flat^-1 z)) (pglue (c;u))=merid c.
Proof.
  refine (ap_compose (fun z=>flat^-1 z) pr1 (pglue (c;u)) @ _).
  change (ap pr1 (ap (@Pushout_rec _ _ _
    (functor_sigma (const_tt C) (fun _=>idmap)) (functor_sigma (const_tt C) (pod_e P))
    (sig (fam_podescent P))
    (fun '(b;pb)=> (pushl b;pb)) (fun '(d;pd)=>(pushr d;pd))
    (fun '(c';u')=>flatten_pod_glue P c' (idpath (m c' u')))) (pglue (c;u)))=merid c).
  rewrite (@Pushout_rec_beta_pglue _ _ _ _ _ _ _ _ _ (c;u)).
  apply ap_pr1_path_sigma.
Defined.
Let outer_edge (c:C)(u:U) :
  ap outer (pglue (c;u))=jglue u (m c u).
Proof.
  refine (equiv_pushout_pglue _ _ _ _ _ (c;u) @ _).
  exact (concat_p1 _ @ concat_1p _).
Defined.
Local Definition read_flat : (fun z=>pr1(flat^-1 z)) == picture o outer.
Proof.
  snapply Pushout_ind.
  - intros [[] u]. reflexivity.
  - intros [[] u]. reflexivity.
  - intros [c u]. refine (@transport_paths_FlFr _ _ (fun z=>pr1(flat^-1 z)) (picture o outer)
      _ _ _ _ @ _). apply moveR_Vp_p_inv,equiv_p1_1q.
    refine (flatten_edge c u @ _).
    refine (_ @ (ap_compose outer picture (pglue (c;u)))^).
    refine (_ @ (ap (ap picture) (outer_edge c u))^).
    refine (_ @ (Join_rec_beta_jglue _ _ _ u (m c u))^).
    exact (ap merid (eissect (tu u) c)^).
Defined.
Definition projection_picture (z:Join U U) :
  TorusHopfCoordinates.translated_projection C U m l r z=picture z :=
  read_flat (outer^-1 z) @ ap picture (eisretr outer z).
End Clutch.

Module W:=CDNormalizerAction.CDNormalizerAction.
Module S:=SuspendedComplexHopf.SuspendedComplexHopf.
Section Reflection.
Context `{Univalence}.
Local Notation C:=(psphere@{Set} 1).
Local Notation J:=(Join C C).
Local Notation m:=sgop_s1.
Local Notation bar:=HopfStage.complex_conj.
Let la (c:C):IsEquiv (m c):=isequiv_hspace_left_op c.
Let ra (u:C):IsEquiv (fun c=>m c u):=isequiv_hspace_right_op u.
Let ratio:=angle C C m ra.
Let draw:=picture C C m ra.
Let rt (u:C):C <~> C:=Build_Equiv _ _ (fun c=>m c u) (ra u).
Local Definition ratio_equation (a b:C):m (ratio a b) a=b:=eisretr (rt a) b.
Local Definition ratio_reflect (a b:C):ratio (bar b) (bar a)=ratio a b.
Proof.
  apply (equiv_inj (rt (bar b))). refine (ratio_equation _ _ @ _).
  pose (v:=ratio a b).
  change (bar a=m v (bar b)).
  refine (_ @ ap (fun c=>m v (bar c)) (ratio_equation a b)).
  symmetry. refine (ap (m v) (HopfStage.complex_conj_distr v a) @ _).
  refine (ap (m v) (commutative_sgop_s1 (bar a) (bar v)) @ _).
  refine (associative_sgop_s1 v (bar v) (bar a) @ _).
  refine (ap (fun z=>m z (bar a)) (commutative_sgop_s1 v (bar v)
      @ HopfStage.complex_left_inverse v) @ leftidentity_s1 _).
Defined.
Definition draw_bare : draw o W.bare == susp_neg C o draw.
Proof.
  snapply Join_ind_FlFr; try reflexivity. intros a b. apply equiv_p1_1q.
  refine (ap_compose W.bare draw (jglue a b) @ _).
  refine (ap (ap draw) (W.edge bar bar a b) @ ap_V draw (jglue (bar b) (bar a)) @ _).
  refine (ap inverse (Join_rec_beta_jglue _ _ _ (bar b) (bar a)) @ _).
  refine (ap (fun c=> (merid c)^) (ratio_reflect a b) @ _).
  refine (_ @ (ap_compose draw (susp_neg C) (jglue a b))^).
  refine (_ @ (ap (ap (susp_neg C)) (Join_rec_beta_jglue _ _ _ a b))^).
  symmetry. exact (@Susp_rec_beta_merid C (Susp C) South North (fun c=>(merid c)^) (ratio a b)).
Defined.
Local Definition actual := TorusHopfCoordinates.translated_projection C C m la ra.
Local Definition actual_draw (z:J):actual z=draw z:=projection_picture C C m la ra z.
(** Multiplying on the right by j covers the antipode on the Hopf base. *)
Definition weyl_projection (x:J):actual (W.weyl x)=QuaternionicCircleBundle.sphere2_antipodal (actual x) :=
  actual_draw (W.weyl x) @ ap draw (W.weyl_bare x) @ draw_bare x @
  (ap (susp_neg C) (actual_draw x))^ @ (WindingClutch.sphere2_antipodal_pole_reversal (actual x))^.
Local Notation sphere:=(psphere@{Set} 3).
Local Notation basis:=HopfStage.join_circles_sphere3.
Local Notation mult:=(@hspace_op sphere HopfStage.sphere3_hspace).
Local Notation jop:=(@hspace_op (pjoin C C) HopfStage.join_circle_hspace).
Local Notation unitj:=(@joinr C C North).
Definition j:sphere:=basis unitj.
Definition south_value:S.eta j=South :=
  ap actual (eissect (pointed_equiv_equiv basis) unitj) @ actual_draw unitj.
Definition right_j (a:sphere):
  S.eta (mult a j)=QuaternionicCircleBundle.sphere2_antipodal (S.eta a).
Proof.
  pose (x:=basis^-1* a).
  refine (ap actual (eissect (pointed_equiv_equiv basis) _) @ _).
  refine (ap (fun y:J=>actual (jop x y)) (eissect (pointed_equiv_equiv basis) unitj) @ _).
  exact (ap actual (W.weyl_is_right_j x) @ weyl_projection x).
Defined.
End Reflection.

Module D:=CDProjectiveDescent.CDProjectiveDescent.
Module P:=CDProjectiveCover.CDProjectiveCover.
Section PoleIdentification.
Context `{Univalence}.
Local Notation O2:=two_point_origin.
Local Notation triple:=QuaternionicCircleBundle.label_join.
Local Notation anti:=QuaternionicCircleBundle.sphere2_antipodal.
Local Notation sphere:=(psphere@{Set} 3).
Local Notation mu:=(@hspace_op sphere HopfStage.sphere3_hspace).
Local Definition labels (t:two_point_sets):Type:=t.1.
Local Definition carry {t u:two_point_sets}(p:t=u)(z:plane_family t):
  transport plane_family p z=triple (transport labels p) z.
Proof. destruct p. symmetry. apply QuaternionicCircleBundle.label_join_identity. Defined.
Definition deck (s:psphere 2):P.double_cover s=P.double_cover (anti s).
Proof.
  pose (p:=@FlagLabelPath.FlagLabelPath.by_equivalence _ O2 O2 equiv_negb).
  pose (z:=ProjectivePlane.sphere_to_plane_fiber s).
  change ((O2;z)=(O2;ProjectivePlane.sphere_to_plane_fiber (anti s)):>real_projective_plane).
  refine (path_sigma plane_family (O2;z) (O2;ProjectivePlane.sphere_to_plane_fiber (anti s)) p _).
  refine (carry p z @ _ @ (eissect (equiv_bool_pow_sphere 3) (triple negb z))^).
  apply (ap (fun f:Bool->Bool=>triple f z)).
  exact (path_forall _ _ (@FlagLabelPath.FlagLabelPath.on_sign _ O2 O2 equiv_negb)).
Defined.
Local Opaque S.eta D.sphere_action HopfStage.sphere3_hspace.
Definition north_pole (a:sphere):
  D.projected_action a (joinl true)=P.double_cover (S.eta a).
Proof.
  change (P.double_cover (D.sphere_action a North)=P.double_cover (S.eta a)).
  refine (ap (fun y=>P.double_cover (D.sphere_action a y)) (point_eq S.eta)^ @ _).
  refine (ap P.double_cover (D.sphere_action_beta a (point sphere)) @ _).
  exact (ap (P.double_cover o S.eta) (@hspace_right_identity _ HopfStage.sphere3_hspace a)).
Defined.
Definition south_pole (a:sphere):
  D.projected_action a (joinl false)=P.double_cover (anti (S.eta a)).
Proof.
  change (P.double_cover (D.sphere_action a South)=P.double_cover (anti (S.eta a))).
  refine (ap (fun y=>P.double_cover (D.sphere_action a y)) south_value^ @ _).
  exact (ap P.double_cover (D.sphere_action_beta a j @ right_j a)).
Defined.
Definition poles (a:sphere):
  D.projected_action a (joinl true)=D.projected_action a (joinl false) :=
  north_pole a @ deck (S.eta a) @ (south_pole a)^.
End PoleIdentification.
End CDProjectiveHopfWeyl.
