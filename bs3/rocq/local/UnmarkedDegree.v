From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require FrameGenerators MarkedCoverDegrees SingleMarkCover FiberMarkDegree.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module UnmarkedDegree.
Local Notation R:=RotationTorsors.RotationTorsors.base.
Local Notation ax:=RotationTorsors.RotationTorsors.axes.
Local Notation dg:=OctahedralOrbits.OctahedralOrbits.diagonals.
Local Notation P:=FlagOrbits.FlagOrbits.presentation.
Local Notation Q:=OctahedralDimension.OctahedralDimension.direction.
Local Notation ori:=FrameOrientation.FrameOrientation.direction_orientation.
Local Notation pos:=ChamberSigns.ChamberSigns.positive.
Local Notation blank:=SingleMarkCover.SingleMarkCover.blank.
Local Notation ff:=FrameTopCohomology.FrameTopCohomology.chamber_indices.
Local Notation ef:=FrameTopPresentation.FrameTopPresentation.edge_finite.
Local Notation deg:=FiberMarkDegree.FiberMarkDegree.degree.
Section Geometry.
Context `{Univalence}.
Definition unit_finite (t:R):Finite(blank t):=finite_unit.
Definition base:ChamberCoverCounts.ChamberCoverCounts.faces blank :=
 SingleMarkCover.SingleMarkCover.forget ax
 (ChamberCoverCounts.ChamberCoverCounts.axis MarkedCoverDegrees.MarkedCoverDegrees.origin).
Context (c:FrameGenerators.FrameGenerators.frames_charts)(X:pType).
Definition axis (r:ChamberCoverCounts.ChamberCoverCounts.faces ax) w:=
 deg P Q ori pos c X blank ax (fun _ _=>tt) (ff blank unit_finite)(ff ax MarkedCoverDegrees.MarkedCoverDegrees.a_finite)
 (ef ax MarkedCoverDegrees.MarkedCoverDegrees.a_finite) MarkedBaseConnectivity.MarkedBaseConnectivity.axis_base_connected
 ChamberDual.ChamberDual.local_connected r base 3 (SingleMarkCover.SingleMarkCover.axis_three base) w.
Definition diagonal (r:ChamberCoverCounts.ChamberCoverCounts.faces dg) w:=
 deg P Q ori pos c X blank dg (fun _ _=>tt) (ff blank unit_finite)(ff dg MarkedCoverDegrees.MarkedCoverDegrees.d_finite)
 (ef dg MarkedCoverDegrees.MarkedCoverDegrees.d_finite) MarkedBaseConnectivity.MarkedBaseConnectivity.diagonal_base_connected
 ChamberDual.ChamberDual.local_connected r base 4 (SingleMarkCover.SingleMarkCover.diagonal_four base) w.
End Geometry.
End UnmarkedDegree.
