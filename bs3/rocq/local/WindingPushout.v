From HoTT Require Import Basics Types Pointed HFiber Truncations Colimits.Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Homotopy Require Import Cofiber.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require BinaryOctahedral OctahedralRelations.
Require Import ProjectivePlane PlaneCofiber QuaternionicCircleBundle FiniteOrbitDelooping OrbitSimpleConnectivity.

Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.

Local Definition connected_pushout `{Univalence} {A B C : Type} (f : A -> B) (g : A -> C)
  (a : A) (b0 : IsConnected (Tr 0) B) (c0 : IsConnected (Tr 0) C) :
  IsConnected (Tr 0) (Pushout f g).
Proof.
  apply isconnected_from_elim. intros Z zset h. exists (h (pushl (f a))).
  snapply Pushout_ind.
  - intro b. apply (Trunc_rec (ap (h o pushl)) (@merely_path_is0connected _ _ b0 b (f a))).
  - intro c. refine (_ @ (ap h (pglue a))^).
    exact (Trunc_rec (ap (h o pushr)) (@merely_path_is0connected _ _ c0 c (g a))).
  - intro t. apply path_ishprop.
Defined.
Definition winding_plane_connected `{Univalence} : IsConnected (Tr 0) real_projective_plane.
Proof.
  refine (@isconnected_equiv' (Tr 0) _ _ (pointed_equiv_equiv projective_plane_double_cofiber)^-1%equiv _).
  apply (connected_pushout _ _ base); exact _.
Defined.
Definition winding_projection_connected `{Univalence} n : IsConnMap (Tr 0) (winding_circle_projection n).
Proof.
  apply conn_map_pr1. intro y. pose proof (winding_bundle_circle_fibers n y) as e. strip_truncations.
  exact (@isconnected_equiv' (Tr 0) _ _ e^-1%equiv _).
Defined.
Definition winding_total_connected `{Univalence} n : IsConnected (Tr 0) (winding_circle_total n) :=
  @isconnected_conn_map_isconnected (Tr 0) _ _ (winding_circle_projection n)
    (winding_projection_connected n) winding_plane_connected.
Definition winding_overlap_connected `{Univalence} : IsConnected (Tr 0) winding_overlap :=
  connected_pushout (winding_circle_map 4) (winding_circle_map 3) (point (winding_circle_total 1))
    (winding_total_connected 4) (winding_total_connected 3).

Definition overlap_origin `{Univalence} : winding_overlap := pushl (point (winding_circle_total 4)).
Definition overlap_surjective_loops `{Univalence} (p : winding_overlap_projection overlap_origin =
  winding_overlap_projection overlap_origin) :
  merely (hfiber (@ap _ _ winding_overlap_projection overlap_origin overlap_origin) p).
Proof.
  pose (x := point (winding_circle_total 4)).
  pose (c := @isconnmap_ap_isconnmap _ (-1) _ _ (winding_circle_projection 4)
    (winding_projection_connected 4) x x).
  refine (Trunc_functor (-1) _ (@center _ (c p))). intros [q e].
  exists (ap (pushl' (winding_circle_map 4) (winding_circle_map 3)) q).
  exact ((ap_compose (pushl' (winding_circle_map 4) (winding_circle_map 3)) winding_overlap_projection q)^ @ e).
Defined.

(** Every vertical loop of the four-winding circle bundle dies under
    projection to RP². One such loop normally generating the fifth
    vertex is sufficient for simple connectedness of the glued space. *)
Definition vertical_origin `{Funext} := (point (winding_circle_total 4)).2.
Definition vertical_into_overlap `{Univalence} (t : plane_winding_bundle 4 (point real_projective_plane))
  : winding_overlap := pushl (point real_projective_plane;t).
Definition vertical_pushes_to_constant `{Univalence} (p : vertical_origin = vertical_origin) :
  ap winding_overlap_projection (ap vertical_into_overlap p) = 1 :=
  (ap_compose vertical_into_overlap winding_overlap_projection p)^ @ ap_const p (point real_projective_plane).

Definition winding_pushout_simply_connected `{Univalence} {W : Type} (r : winding_overlap -> W)
  (cw : IsConnected (Tr 0) W) (p : vertical_origin = vertical_origin)
  (gen : normally_generating_loop (ap r (ap vertical_into_overlap p))) :
  IsConnected (Tr 1) (Pushout winding_overlap_projection r) :=
  simply_connected_orbit_pushout overlap_origin winding_overlap_projection r
    winding_overlap_connected winding_plane_connected cw overlap_surjective_loops
    (ap vertical_into_overlap p) (vertical_pushes_to_constant p) gen.

Local Definition group_action_on_paths {X Y : Type} (f : X -> Y) (x : X) :
  GroupHomomorphism (Pi1 [X,x]) (Pi1 [Y,f x]).
Proof.
  refine (@Build_GroupHomomorphism (Pi1 [X,x]) (Pi1 [Y,f x]) (Trunc_functor 0 (@ap _ _ f x x)) _).
  intros u v. strip_truncations. exact (ap tr (ap_pp f u v)).
Defined.

(** A binary octahedral fundamental-group computation with the specified
    vertical generator supplies exactly the normal-generation hypothesis. *)
Definition binary_vertical_generates `{Univalence} {W : Type} {w : W} (u : w=w)
  (q : GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group (Pi1 [W,w]))
  (a : q BinaryOctahedral.BinaryOctahedral.a = tr u) : normally_generating_loop u.
Proof.
  intros Z tz f kill p. pose (v := group_action_on_paths f w).
  pose (z := grp_homo_compose v q).
  assert (ka : z BinaryOctahedral.BinaryOctahedral.a = mon_unit).
  { exact (ap v a @ ap tr kill). }
  pose (r := OctahedralRelations.OctahedralRelations.quarter_turn_normally_generates z ka
    (q^-1 (tr p))).
  apply (@equiv_inj _ _ (@tr 0 (f w=f w)) _).
  exact ((ap v (eisretr q (tr p)))^ @ r).
Defined.
