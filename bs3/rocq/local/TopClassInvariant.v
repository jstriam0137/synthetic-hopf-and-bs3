From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import FlagCells FlagDimension OrbitDimension.
Require ChamberIntegral ExactIncidence MarkedDual.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module TopClassInvariant.
Module K:=ChamberCollection.ChamberCollection.
Module M:=MarkedDual.MarkedDual.
Module T:=ChamberIntegral.ChamberIntegral.
Module G:=CellularIncidence.CellularIncidence.
Module E:=ExactIncidence.ExactIncidence.
Section Cohomology.
Context `{Univalence} {I:Type}(P:I->FlagPresentation)(Q:forall i,flag_realization(P i)->Type)
 (pos:forall i,flag_triangle(P i)->Bool)
 (ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))
 (fc:G.F.region_charts P Q)(ec:G.B.edge_charts P Q)
 (fo:forall d,tr(fc d)=ori d.1 (pushr d.2))
 (eo:forall e,tr(ec e)=ori e.1 (pushl(coeq(flag_tgt(P e.1)e.2))))
 (X:pType)(dv:dimension_at_most 1 (corner_frames P Q))(df:dimension_at_most 1 (face_frames P Q))
 (ff:Finite(G.F.regions P))(ef:Finite(G.B.edge_indices P))(cl:IsConnected (Tr 1) (loops X)).
Local Instance fd:DecidablePaths(G.F.regions P):=@decidablepaths_finite _ _ ff.
Local Instance ed:DecidablePaths(G.B.edge_indices P):=@decidablepaths_finite _ _ ef.
Context (closed:forall i,T.C.closed (M.D.side_at(P i))(pos i))(root:G.F.regions P).
Local Notation sign:=(M.positive P pos).
Local Notation geo:=(G.realize P Q fc X).
Local Notation spike:=(K.single sign X root).
Definition detects (w v:K.S.weight X)(p:geo(spike w)=geo(spike v)):merely(w=v).
Proof.
 pose proof (E.exact_incidence P Q ori fc ec fo eo X dv df ff cl _ _ p) as e.
 pose proof (@merely_equiv_fin _ ff) as ne. strip_truncations. destruct e as [m r].
 pose (en:=ne^-1%equiv). pose (g:=T.total sign X _ en).
 pose proof (T.stokes (M.side P) sign X (T.C.global P pos closed) _ en ef m (spike v)) as h.
 strip_truncations. exact(tr ((T.total_single sign X _ en root w)^ @ ap g r @ h @ T.total_single sign X _ en root v)).
Defined.
Definition injective (w v:Tr 0 (K.S.weight X))
 (p:Trunc_functor 0 (fun w=>geo(spike w)) w=Trunc_functor 0 (fun w=>geo(spike w)) v):w=v.
Proof.
 revert p. strip_truncations. intro p. apply (equiv_path_Tr _ _).
 exact(Trunc_rec (detects w v) ((equiv_path_Tr _ _)^-1 p)).
Defined.
End Cohomology.
End TopClassInvariant.
