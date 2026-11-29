From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces.Finite Require Import Finite.
Require OrientedTopClass FrameTopPresentation ChamberSigns EdgeOrbits.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module FrameGenerators.
Section Frames.
Context `{Univalence}.
Definition frames_charts:=OrientedTopClass.OrientedTopClass.charts FrameTopPresentation.FrameTopPresentation.F.presentation FrameTopPresentation.FrameTopPresentation.D.direction FrameTopPresentation.FrameTopPresentation.O.direction_orientation.
Definition available:merely frames_charts:=OrientedTopClass.OrientedTopClass.choose FrameTopPresentation.FrameTopPresentation.F.presentation FrameTopPresentation.FrameTopPresentation.D.direction FrameTopPresentation.FrameTopPresentation.O.direction_orientation
 FrameTopPresentation.FrameTopPresentation.F.finite_chamber_orbits EdgeOrbits.EdgeOrbits.finite_edge_orbits.
Context (c:frames_charts)(M:FrameTopPresentation.FrameTopPresentation.R.base->Type)(fin:forall t,Finite(M t))(X:pType).
Local Notation P0:=FrameTopPresentation.FrameTopPresentation.F.presentation.
Local Notation Q0:=FrameTopPresentation.FrameTopPresentation.D.direction.
Local Notation ori:=FrameTopPresentation.FrameTopPresentation.O.direction_orientation.
Local Notation phi:=(@pr1 _ M).
Local Notation ff:=(FrameTopCohomology.FrameTopCohomology.chamber_indices M fin).
Local Notation ef:=(FrameTopPresentation.FrameTopPresentation.edge_finite M fin).
Definition one := OrientedTopClass.OrientedTopClass.single P0 phi ChamberSigns.ChamberSigns.positive X ff.
Definition realization:=OrientedTopClass.OrientedTopClass.realize P0 Q0 ori phi c X.
Definition shift (conn:IsConnected(Tr 0)(sig M)) :=
 OrientedTopClass.OrientedTopClass.shift P0 Q0 ori phi ChamberSigns.ChamberSigns.positive c X ff ef conn ChamberDual.ChamberDual.local_connected.
Definition represents (conn:IsConnected(Tr 0)(sig M))(cx:IsConnected(Tr 2) X)(cl:IsConnected(Tr 1)(loops X)) :=
 OrientedTopClass.OrientedTopClass.generation P0 Q0 ori phi ChamberSigns.ChamberSigns.positive c X ff ef conn ChamberDual.ChamberDual.local_connected
 (FrameTopCohomology.FrameTopCohomology.corner_dim M fin)(FrameTopCohomology.FrameTopCohomology.edge_dim M fin)(FrameTopCohomology.FrameTopCohomology.face_dim M fin) cx cl.
End Frames.
End FrameGenerators.
