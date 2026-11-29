From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Spaces Require Import Circle.
From HoTT.Colimits Require Import Pushout.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells.
Require OrientedTopClass CirclePairing.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Local Set Universe Minimization ToSet.
Module EmptyCochain.
Definition empty_wave (X:pType)(q:Circle):@CirclePairing.CirclePairing.wave X 1 q=1.
Proof. revert q. refine(Circle_ind (fun q=>@CirclePairing.CirclePairing.wave X 1 q=1) 1 _).
 rewrite transport_paths_Fl. unfold CirclePairing.CirclePairing.wave. rewrite Circle_rec_beta_loop. reflexivity.
Defined.
Definition empty_nerve {A B E:Type}(f:E->A)(g:E->B)(X:pType)(x:Pushout f g):
 BoundaryCochains.BoundaryCochains.cocycle f g X (fun _=>1) x=point X.
Proof. revert x. refine(Pushout_ind _ (fun _=>1)(fun _=>1) _). intro e.
 rewrite transport_paths_Fl. unfold BoundaryCochains.BoundaryCochains.cocycle.
 rewrite Pushout_rec_beta_pglue. reflexivity.
Defined.
Section Geometry.
Context `{Univalence}{I J:Type}(S:I->FlagPresentation)(Q:forall i,flag_realization(S i)->Type)
 (ori:forall i x,FrameOrientation.FrameOrientation.orientation(Q i x))(m:J->I)
 (pos:forall i,flag_triangle(S i)->Bool)(ch:OrientedTopClass.OrientedTopClass.charts S Q ori)(X:pType).
Local Notation S':=(fun j=>S(m j)). Local Notation Q':=(fun j=>Q(m j)).
Context (ff:Finite(FlagTopCochains.FlagTopCochains.regions S'))(r:FlagTopCochains.FlagTopCochains.regions S').
Local Notation geo:=(OrientedTopClass.OrientedTopClass.realize S Q ori m ch X).
Local Notation one:=(OrientedTopClass.OrientedTopClass.single S m pos X ff r).
Definition empty:geo(one (ChamberCollection.ChamberCollection.zero X))=const(point X).
Proof.
 unfold OrientedTopClass.OrientedTopClass.single,ChamberCollection.ChamberCollection.single. rewrite ChamberCollection.ChamberCollection.put_null.
 apply path_forall;intro x. unfold OrientedTopClass.OrientedTopClass.realize,CellularIncidence.CellularIncidence.realize.
 refine(ap (fun k=>BoundaryCochains.BoundaryCochains.cocycle _ _ X k _) _ @ empty_nerve _ _ X _).
 apply path_forall;intro e. apply empty_wave.
Defined.
End Geometry.
End EmptyCochain.
