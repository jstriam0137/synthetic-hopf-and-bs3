From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require ChamberMarkSquare MarkedCoverDegrees UnmarkedDegree.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module FrameChamberSquare.
Local Notation P:=FlagOrbits.FlagOrbits.presentation.
Local Notation Q:=OctahedralDimension.OctahedralDimension.direction.
Local Notation pos:=ChamberSigns.ChamberSigns.positive.
Local Notation ori:=FrameOrientation.FrameOrientation.direction_orientation.
Local Notation R:=RotationTorsors.RotationTorsors.base.
Local Notation ax:=RotationTorsors.RotationTorsors.axes.
Local Notation dg:=OctahedralOrbits.OctahedralOrbits.diagonals.
Local Notation both:=MarkedBaseConnectivity.MarkedBaseConnectivity.both.
Local Notation blank:=SingleMarkCover.SingleMarkCover.blank.
Section Geometry.
Context `{Univalence}.
Definition structure (M:R->Type)(fin:forall t,Finite(M t)) r con:=
 ChamberMarkSquare.ChamberMarkSquare.Build_mark P Q M r 
 (FrameTopCohomology.FrameTopCohomology.chamber_indices M fin)(FrameTopPresentation.FrameTopPresentation.edge_finite M fin) con
 (FrameTopCohomology.FrameTopCohomology.corner_dim M fin)(FrameTopCohomology.FrameTopCohomology.edge_dim M fin)
 (FrameTopCohomology.FrameTopCohomology.face_dim M fin).
Local Definition blank_connected:IsConnected(Tr 0)(sig blank).
Proof.
 apply isconnected_from_elim. intros Z hz f. exists(f(RotationTorsors.RotationTorsors.origin;tt)).
 intros [[t p] []]. strip_truncations. destruct p. reflexivity.
Defined.
Local Notation rJ:=MarkedCoverDegrees.MarkedCoverDegrees.origin.
Local Notation rA:=(ChamberCoverCounts.ChamberCoverCounts.axis rJ).
Local Notation rD:=(ChamberCoverCounts.ChamberCoverCounts.diagonal rJ).
Local Notation rU:=UnmarkedDegree.UnmarkedDegree.base.
Definition axis_mark:=structure ax MarkedCoverDegrees.MarkedCoverDegrees.a_finite rA MarkedBaseConnectivity.MarkedBaseConnectivity.axis_base_connected.
Definition diagonal_mark:=structure dg MarkedCoverDegrees.MarkedCoverDegrees.d_finite rD MarkedBaseConnectivity.MarkedBaseConnectivity.diagonal_base_connected.
Definition flag_mark:=structure both MarkedCoverDegrees.MarkedCoverDegrees.both_finite rJ MarkedBaseConnectivity.MarkedBaseConnectivity.flag_base_connected.
Definition blank_mark:=structure blank UnmarkedDegree.UnmarkedDegree.unit_finite rU blank_connected.
Context (c:FrameGenerators.FrameGenerators.frames_charts).
Local Notation loc:=ChamberDual.ChamberDual.local_connected.
Local Notation closed:=ChamberIncidences.ChamberIncidences.all_edges.
Local Notation n4:=(ChamberCoverCounts.ChamberCoverCounts.axis_four rA).
Local Notation n3:=(ChamberCoverCounts.ChamberCoverCounts.diagonal_three rD).
Local Notation na:=(SingleMarkCover.SingleMarkCover.axis_three rU).
Local Notation nd:=(SingleMarkCover.SingleMarkCover.diagonal_four rU).
Definition solve (Z:pType) cx cl:=
 ChamberMarkSquare.ChamberMarkSquare.descend P Q pos ori c ax dg blank (fun _=>tt) axis_mark diagonal_mark flag_mark blank_mark
 Z cx cl loc loc loc closed n4 n3 na nd.
Definition joint (X:pType) cx cl:=
 ChamberMarkSquare.ChamberMarkSquare.joint P Q pos ori c ax dg blank (fun _=>tt) axis_mark diagonal_mark blank_mark
 X cx cl loc loc loc closed closed na nd.
End Geometry.
End FrameChamberSquare.
