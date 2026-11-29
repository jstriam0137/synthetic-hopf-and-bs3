From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells.
Require OrientedTopClass WaveAddition.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module OneChamberAddition.
Section Geometry.
Context `{Univalence}{I J:Type}(P:I->FlagPresentation)(Q:forall i,flag_realization(P i)->Type)
 (ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))(m:J->I)
 (pos:forall i,flag_triangle(P i)->Bool)(ch:OrientedTopClass.OrientedTopClass.charts P Q ori)(Y:pType).
Local Notation P':=(fun j=>P(m j)). Local Notation Q':=(fun j=>Q(m j)).
Local Notation X:=(loops Y).
Local Notation geo:=(OrientedTopClass.OrientedTopClass.realize P Q ori m ch X).
Context (ff:Finite(FlagTopCochains.FlagTopCochains.regions P'))(root:FlagTopCochains.FlagTopCochains.regions P').
Local Notation one:=(OrientedTopClass.OrientedTopClass.single P m pos X ff root).
Definition difference (w:ChamberSlides.ChamberSlides.weight X) x:
 geo(one w) x=geo(one (ChamberCollection.ChamberCollection.sumw X 4 (fun _=>w))) x @
 (geo(one (ChamberCollection.ChamberCollection.sumw X 3 (fun _=>w))) x)^ :=
 @WaveAddition.WaveAddition.four_minus_three _ _ P' Q'
 (OrientedTopClass.OrientedTopClass.faces P Q ori ch o PulledWaveClass.PulledWaveClass.face P m)
 Y (@decidablepaths_finite _ _ ff) (MarkedDual.MarkedDual.positive P' (fun j=>pos(m j))) root w x.
End Geometry.
End OneChamberAddition.
