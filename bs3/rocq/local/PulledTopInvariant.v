From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells FlagDimension OrbitDimension.
Require OrientedTopClass TopClassInvariant.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module PulledTopInvariant.
Section Geometry.
Context `{Univalence} {I J:Type}(P:I->FlagPresentation)(Q:forall i,flag_realization(P i)->Type)
 (ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))
 (m:J->I)(pos:forall i,flag_triangle(P i)->Bool)(c:OrientedTopClass.OrientedTopClass.charts P Q ori)(X:pType).
Local Notation P':=(fun j=>P(m j)). Local Notation Q':=(fun j=>Q(m j)). Local Notation pos':=(fun j=>pos(m j)).
Local Notation geo:=(OrientedTopClass.OrientedTopClass.realize P Q ori m c X).
Context (dv:dimension_at_most 1(corner_frames P' Q'))(df:dimension_at_most 1(face_frames P' Q'))
 (ff:Finite(FlagTopCochains.FlagTopCochains.regions P'))(ef:Finite(FlagCoboundary.FlagCoboundary.edge_indices P'))
 (cl:IsConnected(Tr 1)(loops X))(closed:forall i,ChamberIncidences.ChamberIncidences.closed
 (ChamberDual.ChamberDual.side_at(P i))(pos i))(root:FlagTopCochains.FlagTopCochains.regions P').
Local Notation r:=(OrientedTopClass.OrientedTopClass.single P m pos X ff root).
Local Notation fc:=(OrientedTopClass.OrientedTopClass.faces P Q ori c).
Local Notation ec:=(OrientedTopClass.OrientedTopClass.edges P Q ori c).
Local Notation fr:=(PulledWaveClass.PulledWaveClass.face P m).
Local Notation er:=(PulledWaveClass.PulledWaveClass.edge P m).
Definition injective (w v:Tr 0 (ChamberSlides.ChamberSlides.weight X))
 (e:Trunc_functor 0 (fun a=>geo(r a)) w=Trunc_functor 0 (fun a=>geo(r a)) v):w=v:=
 TopClassInvariant.TopClassInvariant.injective P' Q' pos' (fun j=>ori(m j)) (fc o fr)(ec o er)
 (fun d=>OrientedTopClass.OrientedTopClass.faces_ok P Q ori c (fr d))
 (fun e=>OrientedTopClass.OrientedTopClass.edges_ok P Q ori c (er e)) X dv df ff ef cl (fun j=>closed(m j)) root w v e.
End Geometry.
End PulledTopInvariant.
