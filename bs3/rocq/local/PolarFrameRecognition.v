Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group.
From HoTT.Homotopy Require Import HomotopyGroup.
Require Import WindingPushout TorsorFundamentalGroup MarkedCarrierUniverses.
Require AxialChartSquare RecognizeFrameGroup.
Local Open Scope pointed_scope.
Local Open Scope path_scope.

(** Binary octahedral coordinates at the universe instance of the actual
    axial polar chart. The isomorphism covers the rotation on labels. *)
Module PolarFrameRecognition.
Module R:=AxialChartSquare.AxialChartSquare.R.
Local Notation Y:=AxialChartSquare.AxialChartSquare.frame_family.
Local Notation B:=BinaryOctahedral.BinaryOctahedral.group.
Local Opaque R.rotation_group R.axes R.axes_at_origin.
Section Point.
Context `{Univalence}.
Let family:=Y.
Context (t:family R.origin).
Let w:=(R.origin;t):sig family.
Let q:=grp_homo_compose (torsor_pi_read R.rotation_group)
  (WindingPushout.group_action_on_paths (@pr1 R.base family) w).
Definition recognized:merely {e:GroupIsomorphism B (Pi1 [sig family,w]) &
  forall h,q(e h)=R.quotient h}.
Proof. exact (RecognizeFrameGroup.RecognizeFrameGroup.binary_frame_group t). Defined.
End Point.
End PolarFrameRecognition.
