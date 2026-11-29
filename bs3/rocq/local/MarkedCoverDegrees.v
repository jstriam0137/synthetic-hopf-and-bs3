From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require FiberMarkDegree FrameGenerators ChamberCoverCounts FlagCoverDegree MarkedDimension RotationDegree FlagDisk.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module MarkedCoverDegrees.
Module B:=MarkedBaseConnectivity.MarkedBaseConnectivity.
Module R:=RotationTorsors.RotationTorsors.
Module O:=OctahedralOrbits.OctahedralOrbits.
Section Marked.
Context `{Univalence}.
Definition both_finite (t:R.base):Finite(B.both t):=
 @finite_prod _ _ (MarkedDimension.MarkedDimension.axes_finite t)(MarkedDimension.MarkedDimension.diagonals_finite t).
Definition a_finite:=MarkedDimension.MarkedDimension.axes_finite.
Definition d_finite:=MarkedDimension.MarkedDimension.diagonals_finite.
Definition to_axis (x:sig B.both):sig R.axes:=(x.1;fst x.2).
Definition to_diagonal (x:sig B.both):sig O.diagonals:=(x.1;snd x.2).
Definition origin:ChamberCoverCounts.ChamberCoverCounts.faces B.both:=
 (B.flag0;RotationDegree.RotationDegree.frame_equiv (inr tt)).
Local Notation P:=FlagOrbits.FlagOrbits.presentation.
Local Notation Q:=OctahedralDimension.OctahedralDimension.direction.
Local Notation ori:=FrameOrientation.FrameOrientation.direction_orientation.
Local Notation pos:=ChamberSigns.ChamberSigns.positive.
Local Notation ff:=FrameTopCohomology.FrameTopCohomology.chamber_indices.
Local Notation C:=FiberMarkDegree.FiberMarkDegree.degree.
Context (ch:FrameGenerators.FrameGenerators.frames_charts)(X:pType).
Definition chamber (M:R.base->Type)(fc:forall t,Finite(M t)) r w:=
 FrameGenerators.FrameGenerators.realization ch M X (FrameGenerators.FrameGenerators.one M fc X r w).
Definition shifts:=FrameGenerators.FrameGenerators.shift ch B.both both_finite X B.flag_base_connected.
Definition axis_degree r w:=
 C P Q ori pos ch X R.axes B.both (fun _=>fst) (ff R.axes a_finite)(ff B.both both_finite)
 (FrameTopPresentation.FrameTopPresentation.edge_finite B.both both_finite) B.flag_base_connected
 ChamberDual.ChamberDual.local_connected origin r 4 (ChamberCoverCounts.ChamberCoverCounts.axis_four r) w.
Definition diagonal_degree r w:=
 C P Q ori pos ch X O.diagonals B.both (fun _=>snd) (ff O.diagonals d_finite)(ff B.both both_finite)
 (FrameTopPresentation.FrameTopPresentation.edge_finite B.both both_finite) B.flag_base_connected
 ChamberDual.ChamberDual.local_connected origin r 3 (ChamberCoverCounts.ChamberCoverCounts.diagonal_three r) w.
End Marked.
End MarkedCoverDegrees.
