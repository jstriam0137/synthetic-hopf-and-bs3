From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import FlagCells FlagDimension OrbitDimension.
Require PulledWaveClass ChamberCollection.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module OrientedTopClass.
Module P:=PulledWaveClass.PulledWaveClass.
Module G:=P.G.
Module O:=FrameOrientation.FrameOrientation.
Module K:=ChamberCollection.ChamberCollection.
Module D:=P.D.
Section Charts.
Context `{Univalence} {I:Type}(S:I->FlagPresentation)(Q:forall i,flag_realization(S i)->Type)
 (ori:forall i x,O.orientation(Q i x)).
Record charts:Type:={
 faces:G.F.region_charts S Q;
 edges:G.B.edge_charts S Q;
 faces_ok:forall d,tr(faces d)=ori d.1 (pushr d.2);
 edges_ok:forall e,tr(edges e)=ori e.1 (P.endpoint (S e.1)e.2)
}.
Definition choose (ff:Finite(G.F.regions S))(ef:Finite(G.B.edge_indices S)):merely charts.
Proof.
 pose proof(G.B.choose ff (fun d:G.F.regions S=>O.chart_in_component (ori d.1(pushr d.2)))) as h.
 pose proof(G.B.choose ef (fun e:G.B.edge_indices S=>O.chart_in_component (ori e.1(P.endpoint (S e.1)e.2)))) as k.
 strip_truncations. apply tr. snapply Build_charts.
 - exact(fun d=>(h d).1).
 - exact(fun e=>(k e).1).
 - exact(fun d=>(h d).2).
 - exact(fun e=>(k e).2).
Defined.
Section Pull.
Context {J:Type}(m:J->I)(pos:forall i,flag_triangle(S i)->Bool)(c:charts)(X:pType).
Local Notation S':=(fun j=>S(m j)). Local Notation Q':=(fun j=>Q(m j)).
Local Notation pos':=(fun j=>pos(m j)).
Local Notation cf:=(faces c o P.face S m).
Definition realize (n:G.faces S' X):=G.realize S' Q' cf X n.
Context (ff:Finite(G.F.regions S'))(ef:Finite(G.B.edge_indices S')).
Local Instance fd:DecidablePaths (G.F.regions S'):=@decidablepaths_finite _ _ ff.
Local Instance ed:DecidablePaths (G.B.edge_indices S'):=@decidablepaths_finite _ _ ef.
Local Notation sign:=(D.positive S' pos').
Definition single root w:=K.single sign X root w.
Definition shift (conn:IsConnected (Tr 0) J)(c0:forall i,D.D.connected(S i)(pos i)) u v w n:
 merely(realize(K.S.put sign X u w n)=realize(K.S.put sign X v w n)).
Proof.
 pose proof(D.connected S' pos' conn (fun j=>c0(m j)) v u) as p. strip_truncations.
 exact(P.shift S Q pos ori (faces c)(edges c)(faces_ok c)(edges_ok c) m X ff u v p w n).
Defined.
Definition generation(conn:IsConnected (Tr 0) J)(c0:forall i,D.D.connected(S i)(pos i))
 (dv:dimension_at_most 1(corner_frames S' Q'))(de:dimension_at_most 1(edge_frames S' Q'))
 (dt:dimension_at_most 1(face_frames S' Q'))(cx:IsConnected(Tr 2) X)(cl:IsConnected(Tr 1)(loops X))
 root (g:G.F.total S' Q'->X):merely {w:K.S.weight X & g=realize(single root w)}.
Proof.
 pose proof(G.complete S' Q' cf X dv de dt ff cx cl g) as a. strip_truncations. destruct a as [a h].
 pose proof(K.generates sign X _ realize root (fun f=>shift conn c0 f root) ff a) as v.
 strip_truncations. destruct v as [w b]. exact(tr(w;h^ @ b)).
Defined.
End Pull.
End Charts.
End OrientedTopClass.
