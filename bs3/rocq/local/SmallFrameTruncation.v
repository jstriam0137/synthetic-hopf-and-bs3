From HoTT Require Import Basics Types HSet Truncations HFiber Pointed.
From HoTT.Spaces Require Import Spheres Circle BAut.Bool.
From HoTT.Universes Require Import BAut.
From HoTT.Homotopy Require Import Join Suspension.
From HoTT.WildCat Require Import Core Equiv Universe.
Require Import ProjectivePlane HopfSpinLift SpinAxis CyclicFrameSwitch UniversalAxis.
Require FlagFrameIsotopy FlagPolarComparison MarkedCarrierUniverses.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Module SmallFrameTruncation.
Module P := FlagPolarComparison.FlagPolarComparison.
Local Definition model := {t:axial_weight_kernel 2 & left_axial t.1}.
Local Definition projection : model->axial_weight_kernel 2 := pr1.
Section Model.
Context `{Univalence}.
Definition model_one : IsTrunc 1 (axial_weight_kernel 2) :=
  @istrunc_equiv_istrunc _ _ axial_central_two^-1 1 _.
Local Definition fiber_connected (t:axial_weight_kernel 2):IsConnected (Tr 2) (left_axial t.1).
Proof. exact (@isconnected_equiv' (Tr 2) _ _ (axial_hopf_fiber t.1) (conn_map_to_O (O:=Tr 2) _ t.1)). Defined.
Definition model_connected:IsConnMap (Tr 2) projection := @conn_map_pr1 (Tr 2) _ _ fiber_connected.
Local Definition standard:axis_frames QuaternionicCircleBundle.sphere2_antipodal<~>model :=
  winding_cyclic_left 1 oE axis_frames_winding_one.
Local Notation origin := two_point_origin.
Local Notation E := (Join Bool Bool).
Local Notation sphere := (FlagFrameIsotopy.flag_normal_sphere origin).
Local Notation anti := (FlagFrameIsotopy.common_normal_antipode origin).
Local Definition equator:E<~>Sphere 1 := equiv_S1_Circle^-1 oE PlaneCofiber.to_square^-1.
Local Definition to_sphere:sphere<~>Sphere 2 := emap Susp equator oE equiv_join_susp E.
Local Definition halfturn:FlagFrameIsotopy.flag_plane_reverse origin == idmap.
Proof.
  change (functor_join (negb_baut_bool (polar_signs origin)) (negb_baut_bool (polar_signs origin))==idmap).
  change (functor_join (negb_baut_bool (point (BAut Bool))) (negb_baut_bool (point (BAut Bool)))==idmap).
  rewrite negb_baut_bool_bool_negb. exact PlaneMonodromy.square_half_turn.
Defined.
Local Definition antipodal:to_sphere o anti==QuaternionicCircleBundle.sphere2_antipodal o to_sphere.
Proof.
  intro x. refine (ap to_sphere (functor2_join (fun _:Bool=>1) halfturn x) @ _).
  exact (ap (functor_susp equator) (SpinAxis.join_reflection E x) @ (susp_neg_natural equator _)^ @
    (winding_antipode_reflection (to_sphere x))^).
Defined.
Definition at_origin:axis_frames anti <~> model :=
  standard oE FlagFrameIsotopy.chart_frame_equiv to_sphere (fun x=>ap tr (antipodal x)).
Definition normal_model (T:two_point_sets@{_ Set Set Set}): merely
  (axis_frames (FlagFrameIsotopy.common_normal_antipode T)<~>model).
Proof.
  simple refine (Trunc_rec _ T.2). intro q.
  pose (p:=path_sigma_hprop T two_point_origin q). rewrite p. exact (tr at_origin).
Defined.
Definition flagged_model (T:P.R.base)(i:P.R.axes T)(d:P.M.diagonals T):
  merely (MarkedCarrierUniverses.flag_circle_frames T<~>model) :=
  Trunc_functor (-1) (fun e=>e oE P.normal_frame_equivalence T i d) (normal_model (P.sign_pair T i)).
Definition one_truncation (T:P.R.base)(i:P.R.axes T)(d:P.M.diagonals T):
  IsTrunc 1 (Tr 2 (MarkedCarrierUniverses.flag_circle_frames T)).
Proof.
  simple refine (Trunc_rec _ (flagged_model T i d)). intro e.
  pose (c:=@conn_map_compose (Tr 2) _ _ _ e projection (@conn_map_isequiv (Tr 2) _ _ e _) model_connected).
  pose (t:=Build_Equiv _ _ _ (@isequiv_O_rec_conn_map (Tr 2) _ _ (@istrunc_succ 1 _ model_one) (projection o e) c)).
  exact (@istrunc_equiv_istrunc _ _ t^-1 1 model_one).
Defined.
End Model.
End SmallFrameTruncation.
