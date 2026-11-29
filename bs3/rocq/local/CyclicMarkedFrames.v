From HoTT Require Import Basics Types HSet Pointed Truncations HFiber.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Spaces Require Import Circle.
Require Import CircleGroupGenerator MarkedFrameOrders.
Require AxialCircleGenerator FlagCircleGenerator.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Definition cyclic_from_equivalent_circle_image `{Univalence}
  {X Y:Type}(f:Circle->X)(c:IsConnMap (Tr 0) f)(e:X<~>Y)(y:Y):
  cyclic_loop_presentation Y y.
Proof.
  exact (circle_generates_at (e o f) _ y).
Defined.

Module CyclicMarkedFrames.
Module A:=AxialCircleGenerator.AxialCircleGenerator.
Module F:=FlagCircleGenerator.FlagCircleGenerator.
Module N:=MarkedFrameOrders.MarkedFrameOrders.
Module W:=N.W.
Module R:=W.R.
Section Geometry.
Context `{Univalence}.
Definition signed_cyclic (x:N.O.oriented) : cyclic_loop_presentation _ x :=
  cyclic_from_equivalent_circle_image A.map_from_circle A.map_connected
    (interchange_mark W.frames_at R.vertices) x.
Definition flagged_cyclic (x:W.flagged_frames) : cyclic_loop_presentation _ x :=
  cyclic_from_equivalent_circle_image F.map_from_circle F.map_connected
    (interchange_mark W.frames_at F.C.both) x.
End Geometry.
End CyclicMarkedFrames.
