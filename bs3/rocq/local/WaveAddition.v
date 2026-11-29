From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout.
From HoTT.Spaces Require Import Circle.
Require Import FlagCells.
Require BoundaryCochains CellularIncidence CirclePairing ChamberCollection.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module WaveAddition.
Module P:=CirclePairing.CirclePairing.
Module C:=BoundaryCochains.BoundaryCochains.
Module G:=CellularIncidence.CellularIncidence.
Module K:=ChamberCollection.ChamberCollection.
Section Addition.
Context {A B E:Type}(f:E->A)(g:E->B)(Y:pType).
Local Notation X:=(loops Y).
Local Notation cc:=(C.cocycle f g X).
Local Definition undo {T:Type}{x y z:T}(a:x=y)(b:y=z):((((a@b)^@1)@a)@b)@1=1.
Proof. destruct a,b;reflexivity. Defined.
Definition cocycle_sum (a b:E->loops X)(x:Pushout f g):cc (fun e=>a e @ b e) x=cc a x @ cc b x.
Proof.
 revert x. refine (Pushout_ind (fun x=>cc (fun e=>a e @ b e) x=cc a x @ cc b x) (fun _=>1) (fun _=>1) _).
 intro e. rewrite (transport_paths_FlFr (f:=cc (fun e=>a e @ b e)) (g:=fun x=>cc a x @ cc b x) (pglue e) 1).
 apply equiv_p1_1q. rewrite (P.binary_path (fun a b:X=>a@b) (cc a) (cc b) (pglue e)).
 unfold C.cocycle. rewrite !(Pushout_rec_beta_pglue (f:=f)(g:=g) X _ _ _ e).
 rewrite P.ap_unit,P.unit_ap. hott_simpl. apply undo.
Defined.
End Addition.
Section Geometry.
Context `{Univalence} {I:Type}(P0:I->FlagPresentation)(Q:forall i,flag_realization(P0 i)->Type)
 (fc:G.F.region_charts P0 Q)(Y:pType).
Local Notation X:=(loops Y).
Local Notation geo:=(G.realize P0 Q fc X).
Definition plus (a b:G.faces P0 X):G.faces P0 X:=fun f=>K.plus X (a f)(b f).
Definition eval_sum (a b:G.faces P0 X) x:geo (plus a b) x=geo a x @ geo b x.
Proof.
 unfold G.realize. refine (ap (fun k=>C.cocycle _ _ X k _) _ @ cocycle_sum _ _ Y _ _ _).
 apply path_forall;intro t. unfold G.raw,plus,K.plus,P.value. apply P.wave_sum.
Defined.
Context `{DecidablePaths (G.F.regions P0)}(pos:G.F.regions P0->Bool)(root:G.F.regions P0).
Definition chamber (w:K.S.weight X):=geo(K.single pos X root w).
Definition chamber_sum (a b:K.S.weight X)(x:G.F.total P0 Q):chamber(K.plus X a b)x=chamber a x @ chamber b x.
Proof.
 refine (ap (fun h=>geo h x) _ @ eval_sum _ _ x).
 apply path_forall;intro f;apply path_forall;intro q. unfold K.single,K.S.put,plus,K.plus,K.zero.
 destruct (K.S.test root f);[rewrite K.orient_plus|];hott_simpl.
Defined.
Definition four_minus_three (a:K.S.weight X)(x:G.F.total P0 Q):
 chamber a x=chamber (K.sumw X 4 (fun _=>a)) x @ (chamber (K.sumw X 3 (fun _=>a)) x)^.
Proof.
 change (chamber a x=chamber(K.plus X a (K.sumw X 3 (fun _=>a))) x @ (chamber (K.sumw X 3 (fun _=>a)) x)^).
 rewrite chamber_sum. exact (concat_pp_V _ _)^.
Defined.
End Geometry.
End WaveAddition.
