From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import FlagCells.
Require OrientedTopClass WaveRestriction ChamberCovers.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module FlagCoverDegree.
Section Covers.
Context `{Univalence} {I J L:Type}(S:I->FlagPresentation)(Q:forall i,flag_realization(S i)->Type)
 (ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))
 (m:J->I)(p:L->J)(pos:forall i,flag_triangle(S i)->Bool)(ch:OrientedTopClass.OrientedTopClass.charts S Q ori)(X:pType).
Local Notation SJ:=(fun j=>S(m j)). Local Notation QJ:=(fun j=>Q(m j)).
Local Notation SL:=(fun l=>S(m(p l))). Local Notation QL:=(fun l=>Q(m(p l))).
Definition faces:CellularIncidence.CellularIncidence.F.regions SL->CellularIncidence.CellularIncidence.F.regions SJ:=fun x=>(p x.1;x.2).
Definition forget:CellularIncidence.CellularIncidence.F.total SL QL->CellularIncidence.CellularIncidence.F.total SJ QJ:=fun x=>(p x.1;x.2).
Local Notation gj:=(OrientedTopClass.OrientedTopClass.realize S Q ori m ch X).
Local Notation gl:=(OrientedTopClass.OrientedTopClass.realize S Q ori (m o p) ch X).
Context (fj:Finite(CellularIncidence.CellularIncidence.F.regions SJ))(fl:Finite(CellularIncidence.CellularIncidence.F.regions SL)).
Local Notation si:=(@decidablepaths_finite _ _ fj).
Local Notation li:=(@decidablepaths_finite _ _ fl).
Local Notation sj:=(OrientedTopClass.OrientedTopClass.D.positive SJ (fun j=>pos(m j))).
Local Notation sl:=(OrientedTopClass.OrientedTopClass.D.positive SL (fun l=>pos(m(p l)))).
Context (root:CellularIncidence.CellularIncidence.F.regions SL)
 (move:forall f w h,merely(gl(@ChamberCollection.ChamberCollection.S.put _ li sl X f w h)=gl(@ChamberCollection.ChamberCollection.S.put _ li sl X root w h))).
Definition restricted (a:CellularIncidence.CellularIncidence.faces SJ X):gl (a o faces)=gj a o forget:=
 WaveRestriction.WaveRestriction.restriction SJ QJ (OrientedTopClass.OrientedTopClass.faces S Q ori ch o OrientedTopClass.OrientedTopClass.P.face S m) X a p.
Definition degree (r:CellularIncidence.CellularIncidence.F.regions SJ)(k:nat)(fiber:merely(Fin k<~>hfiber faces r))(w:ChamberCollection.ChamberCollection.S.weight X):
 merely(gj (@ChamberCollection.ChamberCollection.single _ si sj X r w) o forget =
 gl (@ChamberCollection.ChamberCollection.single _ li sl X root (ChamberCollection.ChamberCollection.sumw X k (fun _=>w)))).
Proof.
 pose proof (@ChamberCovers.ChamberCovers.restriction _ _ _ li si faces sj X _ gl root move r k fiber w) as h.
 strip_truncations. exact(tr((restricted _) ^ @ h)).
Defined.
End Covers.
End FlagCoverDegree.
