From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells.
Require FlagChamberSlide.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module PulledWaveClass.
Module F:=FlagChamberSlide.FlagChamberSlide.
Module G:=F.G.
Module D:=F.D.
Module S:=F.S.
Definition endpoint (P:FlagPresentation)(e:flag_edge P):flag_realization P:=pushl(coeq(flag_tgt P e)).
Section Pull.
Context `{Univalence} {I J:Type}(P:I->FlagPresentation)(Q:forall i,flag_realization(P i)->Type)
 (pos:forall i,flag_triangle(P i)->Bool)
 (ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))
 (fc:G.F.region_charts P Q)(ec:G.B.edge_charts P Q)
 (fo:forall d,tr(fc d)=ori d.1 (pushr d.2))
 (eo:forall e,tr(ec e)=ori e.1 (endpoint (P e.1) e.2))
 (m:J->I)(X:pType).
Local Notation P':=(fun j=>P(m j)).
Local Notation Q':=(fun j=>Q(m j)).
Local Notation pos':=(fun j=>pos(m j)).
Definition face (d:G.F.regions P'):G.F.regions P:=(m d.1;d.2).
Definition edge (d:G.B.edge_indices P'):G.B.edge_indices P:=(m d.1;d.2).
Local Notation geo:=(G.realize P' Q' (fc o face) X).
Context (ff:Finite(G.F.regions P'))
 `{DecidablePaths (G.F.regions P')} `{DecidablePaths (G.B.edge_indices P')}.
Definition shift u v (k:@D.D.walk _ _ (D.side P') (D.positive P' pos') v u) w (a:G.faces P' X):
 merely(geo(S.put (D.positive P' pos') X u w a)=geo(S.put (D.positive P' pos') X v w a)):=
 F.shift P' Q' pos' (fun j=>ori(m j)) (fc o face) (ec o edge) (fun d=>fo(face d)) (fun e=>eo(edge e)) X ff u v k w a.
End Pull.
End PulledWaveClass.
