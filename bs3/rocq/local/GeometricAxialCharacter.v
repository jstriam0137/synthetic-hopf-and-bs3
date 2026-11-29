Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Algebra.Groups Require Import Group.
Require Import WindingPushout TorsorFundamentalGroup.
Require AxialChartSquare FrameSubgroupCoordinates.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

Module GeometricAxialCharacter.
Module A:=AxialChartSquare.AxialChartSquare.
Module F:=FrameSubgroupCoordinates.FrameSubgroupCoordinates.
Module R:=F.R.
Local Opaque A.frame_family R.rotation_group R.axes R.axes_at_origin.
Section Axis.
Context `{Univalence}.
Let Y:=A.frame_family.
Context (t:Y R.origin).
Let w:=(R.origin;t):sig Y.
Let q:=grp_homo_compose (torsor_pi_read R.rotation_group)
  (WindingPushout.group_action_on_paths (@pr1 R.base Y) w).
Context (e:GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group (Pi1 [sig Y,w]))(over:forall h,q(e h)=R.quotient h).
Let us:=F.axis_iso Y t e over.
Let below:=F.axis_projects Y t e over.
Local Opaque F.axis_iso.

(** The sign of the actual axial polar projection in the marked-frame
    subgroup coordinates, for any identification of the plane group with C₂. *)
Definition axial:=@A.axial H t e over us below.
Definition with_plane_chart:=@A.with_plane_chart H t e over us below.
End Axis.
End GeometricAxialCharacter.
