From HoTT Require Import Basics Types HSet Truncations Pointed HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import TorsorMarkOrder MarkedFiberCount LocalFrameOrder MarkedCarrierUniverses.
Require MarkedFrameOrders OrientedAxisLoops MarkedBaseConnectivity RotationLoopKernel RotationTorsors.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module SmallMarkedOrders.
Module R:=RotationTorsors.RotationTorsors.
Module O:=OrientedAxisLoops.OrientedAxisLoops.
Module F:=MarkedFrameOrders.MarkedFrameOrders.
Module C:=MarkedBaseConnectivity.MarkedBaseConnectivity.
Local Notation rot24:=RotationLoopKernel.RotationLoopKernel.rotations24.
Section Orders.
Context `{Univalence}.
Definition flag_order (s:flag_circle_space):merely(Pi1 [flag_circle_space,s] <~> Fin 4).
Proof.
 destruct s as [[T t] v]. destruct T as [T u]. revert t v. strip_truncations. destruct u. intros t v.
 refine (count_marked_fibers flag_circle_frames C.both R.origin v t 2 2 _ _ _).
 - exact (mark_loop_count R.rotation_group 24 12 2 ltac:(repeat constructor) 1 rot24
     C.both F.flags12 C.flag_base_connected (R.origin;v)).
 - exact (Trunc_functor (-1) (fun e=>F.two oE e) (LocalFrameOrder.at_flag t)).
 - exact (O.fiber_connected R.origin).
Defined.
Definition pole_order (s:signed_circle_space):merely(Pi1 [signed_circle_space,s] <~> Fin 8).
Proof.
 destruct s as [[T t] v]. destruct T as [T u]. revert t v. strip_truncations. destruct u. intros t v.
 refine (count_marked_fibers signed_circle_frames R.vertices R.origin v t 4 2 _ _ _).
 - exact (mark_loop_count R.rotation_group 24 6 4 ltac:(repeat constructor) 1 rot24
     R.vertices F.verts6 O.connected_marks (R.origin;v)).
 - exact (Trunc_functor (-1) (fun e=>F.two oE e) (LocalFrameOrder.at_pole t)).
 - exact (O.fiber_connected R.origin).
Defined.
End Orders.
End SmallMarkedOrders.
