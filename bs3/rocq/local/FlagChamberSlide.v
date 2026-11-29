From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells.
Require MarkedDual ChamberSlides CellularIncidence.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module FlagChamberSlide.
Module D:=MarkedDual.MarkedDual.
Module S:=ChamberSlides.ChamberSlides.
Module G:=CellularIncidence.CellularIncidence.
Section Move.
Context `{Univalence} {I:Type}(P:I->FlagPresentation)(Q:forall i,flag_realization(P i)->Type)
 (pos:forall i,flag_triangle(P i)->Bool)
 (ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))
 (fc:G.F.region_charts P Q)(ec:G.B.edge_charts P Q)
 (fo:forall d,tr(fc d)=ori d.1 (pushr d.2))
 (eo:forall e,tr(ec e)=ori e.1 (pushl(coeq(flag_tgt(P e.1)e.2))))
 (X:pType)(ff:Finite(G.F.regions P))
 `{DecidablePaths (G.F.regions P)} `{DecidablePaths (G.B.edge_indices P)}.
Local Notation geo:=(G.realize P Q fc X).
Definition shift u v (k:@D.D.walk _ _ (D.side P) (D.positive P pos) v u) w (a:G.faces P X):
 merely(geo(S.put (D.positive P pos) X u w a)=geo(S.put (D.positive P pos) X v w a)).
Proof.
 refine (S.along_walk (D.side P) (D.positive P pos) X _ geo _ u v k w a).
 intros m n. exact (G.add_boundary P Q ori fc ec fo eo X ff m n).
Defined.
End Move.
End FlagChamberSlide.
