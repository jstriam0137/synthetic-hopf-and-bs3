From HoTT Require Import Basics Types HSet Pointed Truncations.
From HoTT.Spaces.Finite Require Import Fin Finite.
Require Import FlagCells FlagDimension OrbitDimension.
Require OrientedTopClass RawTopDetection EmptyCochain FiberMarkDegree.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module MarkedCellClasses.
Section Model.
Context `{Univalence}{I:Type}(S:I->FlagPresentation)(Q:forall i,flag_realization(S i)->Type)
 (pos:forall i,flag_triangle(S i)->Bool)(ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))
 (c:OrientedTopClass.OrientedTopClass.charts S Q ori)(X:pType).
Let T:=FlagTopCochains.FlagTopCochains.total S Q.
Definition domain (M:I->Type):={t:T & M t.1}.
Let P (M:I->Type):=fun j:sig M=>S j.1.
Let R (M:I->Type):=fun j:sig M=>Q j.1.
Definition regions (M:I->Type):=FlagTopCochains.FlagTopCochains.regions (P M).
Definition edges (M:I->Type):=FlagCoboundary.FlagCoboundary.edge_indices (P M).
Definition read (M:I->Type)(x:domain M):FlagTopCochains.FlagTopCochains.total (P M)(R M):=((x.1.1;x.2);x.1.2).
Definition write (M:I->Type)(x:FlagTopCochains.FlagTopCochains.total (P M)(R M)):domain M:=((x.1.1;x.2);x.1.2).
Definition value (M:I->Type)(ff:Finite(regions M))(r:regions M)(w:ChamberSlides.ChamberSlides.weight X):domain M->X:=
 OrientedTopClass.OrientedTopClass.realize S Q ori (@pr1 _ M) c X (OrientedTopClass.OrientedTopClass.single S (@pr1 _ M) pos X ff r w) o read M.
Section One.
Context (M:I->Type)(ff:Finite(regions M))(ef:Finite(edges M))(r:regions M).
Let raw w:=OrientedTopClass.OrientedTopClass.realize S Q ori (@pr1 _ M) c X (OrientedTopClass.OrientedTopClass.single S (@pr1 _ M) pos X ff r w).
Let ev:=value M ff r.
Local Definition convert_gen (hh:forall g,merely{w:ChamberSlides.ChamberSlides.weight X & g=raw w})(g:domain M->X):merely{w:ChamberSlides.ChamberSlides.weight X & g=ev w}.
Proof. pose proof(hh(g o write M)) as h.
 strip_truncations. destruct h as [w e]. apply tr. exists w. apply path_forall;intros [[i y] m].
 exact(apD10 e (read M ((i;y);m))).
Defined.
Definition generates con loc dv de dd cx cl :=convert_gen (OrientedTopClass.OrientedTopClass.generation S Q ori (@pr1 _ M) pos c X ff ef con loc dv de dd cx cl r).
Local Definition convert_det (hh:forall a b,raw a=raw b->merely(a=b)) a b(p:ev a=ev b):merely(a=b).
Proof. refine(hh a b _).
 apply path_forall;intros [[i m] y]. exact(apD10 p ((i;y);m)).
Defined.
Definition detects dv dd cl closed:=convert_det (RawTopDetection.RawTopDetection.detected S Q ori (@pr1 _ M) pos c X dv dd ff ef cl closed r).
Definition empty:ev(ChamberCollection.ChamberCollection.zero X)=const(point X):=
 ap (fun f=>f o read M) (EmptyCochain.EmptyCochain.empty S Q ori (@pr1 _ M) pos c X ff r).
End One.
Section Cover.
Context (M N:I->Type)(drop:forall i,N i->M i)(fm:Finite(regions M))(fn:Finite(regions N))(en:Finite(edges N)).
Definition projection(x:domain N):domain M:=(x.1;drop x.1.1 x.2).
Let base:=FiberMarkDegree.FiberMarkDegree.base M N drop.
Let co (L:I->Type)(ff:Finite(regions L))(r:regions L)(w:ChamberSlides.ChamberSlides.weight X):=
 OrientedTopClass.OrientedTopClass.realize S Q ori (@pr1 _ L) c X (OrientedTopClass.OrientedTopClass.single S (@pr1 _ L) pos X ff r w).
Local Definition convert_nat (rn:regions N)(rm:regions M) k w
 (h:merely(co M fm rm w o FlagCoverDegree.FlagCoverDegree.forget S Q (@pr1 _ M) base=co N fn rn (ChamberCollection.ChamberCollection.sumw X k (fun _=>w)))):
 merely(value M fm rm w o projection=value N fn rn (ChamberCollection.ChamberCollection.sumw X k (fun _=>w))).
Proof. strip_truncations. apply tr,path_forall. intros [[i y] n]. exact(apD10 h (read N ((i;y);n))).
Defined.
Definition degree con loc rn rm k num w:=convert_nat rn rm k w 
 (FiberMarkDegree.FiberMarkDegree.degree S Q ori pos c X M N drop fm fn en con loc rn rm k num w).
End Cover.
End Model.
End MarkedCellClasses.
