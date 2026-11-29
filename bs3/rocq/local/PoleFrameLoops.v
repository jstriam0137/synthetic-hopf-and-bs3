From HoTT Require Import Basics Types Pointed Truncations HFiber.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import ProjectivePlane SpinAxis WindingPushout.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Unset Universe Minimization ToSet.

(** Fix a pole in each simply connected sphere. Every fundamental-group
    element of the frame bundle lifts to a loop based over this section. *)
Section Pole.
Context `{Univalence} {B:Type} (V:B->Type) (s:forall b,V b)
  (Q:forall b,V b->Type) (c:forall b,IsConnected (Tr 1) (V b)).
Definition include_pole_frames : {b:B & Q b (s b)} -> {b:B & sig (Q b)} :=
  functor_sigma idmap (fun b=>@exist _ (Q b) (s b)).
Definition pole_inclusion_connected : IsConnMap (Tr 0) include_pole_frames.
Proof.
  unfold include_pole_frames. apply conn_map_functor_sigma; [|exact _]. intro b. intros [v q].
  exact (@isconnected_equiv' (Tr 0) _ _ (ProjectivePlane.fiber_inclusion_fiber (Q b) (s b) v q)^-1%equiv
    (@isconnected_paths _ 0 _ (c b) (s b) v)).
Defined.
Definition pole_loop_surjection (z:{b:B & Q b (s b)}) :
  forall q, merely (hfiber (WindingPushout.group_action_on_paths include_pole_frames z) q).
Proof.
  simple refine (Trunc_ind _ _). intro p.
  pose (lift:=@isconnmap_ap_isconnmap _ (-1) _ _ include_pole_frames pole_inclusion_connected z z).
  refine (Trunc_functor (-1) _ (@center _ (lift p))). intros [l h]. exact (tr l;ap tr h).
Defined.
End Pole.

