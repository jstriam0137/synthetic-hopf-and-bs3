From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Homotopy Require Import Join HomotopyGroup.
From HoTT.WildCat Require Import Core.
From HoTT.Spaces Require Import Spheres BAut.Bool.
From HoTT.Universes Require Import TruncType.
From HoTT.Algebra.Groups Require Import Group.
Require Import ProjectivePlane PlaneCofiber UniversalAxis SpinAxis FrameFundamentalGroup.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Unset Universe Minimization ToSet.

Definition onto_two_equiv `{Univalence} {X Y:Type} (hx:merely (X<~>Bool)) (hy:merely(Y<~>Bool))
  (f:X->Y)(onto:forall y,merely(hfiber f y)) : IsEquiv f.
Proof.
  pose proof (Trunc_functor (-1) path_universe_uncurried hx) as x.
  pose proof (Trunc_functor (-1) path_universe_uncurried hy) as y.
  clear hx hy. strip_truncations. destruct x^,y^.
  assert (apart:f true <> f false).
  { intro eq. simple refine (Trunc_rec _ (onto (negb (f true)))). intros [[|] z].
    - exact (not_fixed_negb _ z^).
    - exact (not_fixed_negb _ (eq @ z)^). }
  apply isequiv_surj_emb.
  - intro b. exact (contr_inhabited_hprop _ (onto b)).
  - apply isembedding_isinj_hset. intros [|] [|] p; try reflexivity.
    + contradiction (apart p).
    + contradiction (apart p^).
Defined.

Local Definition sign_loops_two `{Univalence}(T:two_point_sets) : merely ((T=T)<~>Bool).
Proof.
  destruct T as [A e]. strip_truncations. destruct e^. apply tr.
  exact ((equiv_bool_aut_bool)^-1 oE (equiv_path_trunctype _ _)^-1 oE
    (equiv_path_sigma_hprop ((Build_HSet Bool;tr e):two_point_sets) ((Build_HSet Bool;tr e):two_point_sets))^-1).
Defined.
Local Definition plane_fiber_connected `{Univalence}(T:two_point_sets) : IsConnected (Tr 1) (plane_family T).
Proof.
  destruct T as [A p]. strip_truncations. destruct p^.
  exact (@isconnected_equiv' (Tr 1) _ _ ProjectivePlane.sphere_to_plane_fiber (isconnected_sn 0)).
Defined.
Definition plane_group_two `{Univalence}(w:real_projective_plane) : merely (Pi1 [real_projective_plane,w] <~> Bool).
Proof.
  refine (Trunc_functor (-1) (fun e=> e oE pi_of_sphere_bundle plane_family plane_fiber_connected _ w)
    (sign_loops_two w.1)).
Defined.
Definition polar_forget_signs `{Univalence} (w:polar_frame_total) := w.1.1.
Local Definition pole_connected `{Funext} (T:two_point_sets) : IsConnected (Tr (-1)) T.1.
Proof. destruct T as [A p]. strip_truncations. destruct p^. exact (contr_inhabited_hprop _ (tr true)). Defined.
Local Definition polar_sphere_connected `{Univalence}(b:polar_base) : IsConnected (Tr 1) (polar_sphere b).
Proof.
  simple refine (@isconnected_join _ (-1) 0 b.1.1 (polar_circle b) (pole_connected b.1) _).
  pose proof (polar_circle_model b) as p. strip_truncations.
  exact (transport (IsConnected (Tr 0)) p (isconnected_sn (-1))).
Defined.
Local Definition polar_frames_connected `{Univalence}(b:polar_base) : IsConnected (Tr 0) (axis_frames (polar_antipode b)).
Proof.
  refine (@isconnected_sigma (Tr 0) _ _ (@isconnected_pred 0 _ (polar_sphere_connected b)) _).
  intro x. exact (@isconnected_paths _ 0 _ (@isconnected_trunc _ 1 2 (polar_sphere_connected b)) _ _).
Defined.
Local Definition forget_connected `{Univalence} : IsConnMap (Tr 0) polar_forget_signs :=
  @conn_map_compose (Tr 0) _ _ _ (@pr1 polar_base _) (@pr1 two_point_sets _)
    (@conn_map_pr1 (Tr 0) _ _ polar_frames_connected) (@conn_map_pr1 (Tr 0) _ _ UniversalAxis.polar_coeff_connected).
Definition polar_sign_detects_loops `{Univalence}(w:polar_frame_total) :
  let f := @Build_pMap [polar_frame_total,w] [two_point_sets,w.1.1] polar_forget_signs 1 in
  IsEquiv (fmap (pPi 1) f).
Proof.
  intro f. apply onto_two_equiv.
  - pose (e:=@Build_pEquiv' [polar_frame_total,w] [real_projective_plane,polar_frame_plane w] polar_frame_plane 1).
    exact (Trunc_functor (-1) (fun h=>h oE equiv_groupisomorphism (groupiso_pi_functor 0 e))
      (plane_group_two (polar_frame_plane w))).
  - refine (Trunc_functor (-1) (fun h=>h oE (equiv_tr 0 (w.1.1=w.1.1))^-1) (sign_loops_two w.1.1)).
  - intro a. exact (@center _ (@issurj_pi_connmap _ 0 _ _ f forget_connected a)).
Defined.
