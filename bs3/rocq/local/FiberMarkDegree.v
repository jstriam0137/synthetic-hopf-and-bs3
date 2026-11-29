From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import FlagCells.
Require FlagCoverDegree OrientedTopClass.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module FiberMarkDegree.
Section Geom.
Context `{Univalence}{I:Type}(S:I->FlagPresentation)(Q:forall i,flag_realization(S i)->Type)
 (ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))
 (pos:forall i,flag_triangle(S i)->Bool)(c:OrientedTopClass.OrientedTopClass.charts S Q ori)(X:pType)
 (M N:I->Type)(drop:forall i,N i->M i).
Local Notation Pm:=(fun t:sig M=>S t.1). Local Notation Pn:=(fun t:sig N=>S t.1).
Local Notation pi:=(@pr1 _ N).
Definition base (x:sig N):sig M:=(x.1;drop x.1 x.2).
Definition faces:=FlagCoverDegree.FlagCoverDegree.faces S (@pr1 _ M) base.
Context (fm:Finite(FlagTopCochains.FlagTopCochains.regions Pm))(fn:Finite(FlagTopCochains.FlagTopCochains.regions Pn))
 (en:Finite(FlagCoboundary.FlagCoboundary.edge_indices Pn))(conn:IsConnected(Tr 0)(sig N)).
Definition degree s0 (root:FlagTopCochains.FlagTopCochains.regions Pn) r k (num:merely(Fin k<~>hfiber faces r)) w:=
 FlagCoverDegree.FlagCoverDegree.degree S Q ori (@pr1 _ M) base pos c X fm fn root
 (fun f=>OrientedTopClass.OrientedTopClass.shift S Q ori pi pos c X fn en conn s0 f root) r k num w.
End Geom.
End FiberMarkDegree.
