Require BinaryOctahedral.
From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Algebra.Groups Require Import Group Subgroup.
From HoTT.Homotopy Require Import HomotopyGroup.
From HoTT.Colimits Require Import Pushout.
Require Import TorsorFundamentalGroup WindingPushout CoverStabilizer.
Require FrameSubgroupCoordinates MarkedDiagramSquares GeometricSignSquare.
Local Open Scope pointed_scope.
Local Open Scope path_scope.
Module FrameDiagramCoordinates.
Module F:=FrameSubgroupCoordinates.FrameSubgroupCoordinates.
Module S:=MarkedDiagramSquares.MarkedDiagramSquares.
Module P:=S.P.
Module R:=F.R.
Module M:=F.M.
Module C:=GeometricSignSquare.GeometricSignSquare.
Local Notation pm:=WindingPushout.group_action_on_paths.
Local Opaque R.rotation_group R.axes M.diagonals.
Section Frames.
Context `{Univalence}(Y:R.base->Type)(t:Y R.origin).
Let w:=((R.origin;t):sig Y).
Let q:=grp_homo_compose (torsor_pi_read R.rotation_group)(pm (@pr1 R.base Y) w).
Context (e:GroupIsomorphism BinaryOctahedral.BinaryOctahedral.group (Pi1[sig Y,w]))(over:forall h,q(e h)=R.quotient h).
Definition chart {L:Type}:=SubgroupDiagramData.SubgroupDiagramData.complete _ _ _ _ _ _ _ (F.diagram Y t e over) (L:=L).
End Frames.
End FrameDiagramCoordinates.
