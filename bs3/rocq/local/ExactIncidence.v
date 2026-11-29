From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells FlagDimension OrbitDimension.
Require CellularIncidence.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module ExactIncidence.
Module G:=CellularIncidence.CellularIncidence.
Module F:=G.F.
Module P:=G.P.
Module C:=G.C.
Definition wave_faithful {X:pType}(a b:loops(loops X))
 (h:forall t,P.wave a t=P.wave b t):a=b.
Proof.
 pose proof (concat_Ap h loop) as z. unfold P.wave in z.
 rewrite !Circle_rec_beta_loop in z. apply (cancelR a b (h base)).
 exact(z @ eckmann_hilton _ _).
Defined.
Section Boundaries.
Context `{Univalence} {I:Type}(S:I->FlagPresentation)(Q:forall i,flag_realization (S i)->Type)
 (ori:forall t x,FrameOrientation.FrameOrientation.orientation (Q t x))
 (fc:F.region_charts S Q)(ec:G.B.edge_charts S Q)
 (fo:forall d:F.regions S,tr(fc d)=ori d.1 (pushr d.2))
 (eo:forall e:G.B.edge_indices S,tr(ec e)=ori e.1 (pushl(coeq(flag_tgt(S e.1)e.2))))
 (X:pType)(dv:dimension_at_most 1 (corner_frames S Q))(df:dimension_at_most 1 (face_frames S Q))
 (ff:Finite(F.regions S))(cl:IsConnected (Tr 1) (loops X)).
Local Notation Y:=(loops X).
Local Notation l:=(F.l S). Local Notation r:=(F.r S).
Local Notation src:=(C.source l r Q). Local Notation tgt:=(C.target l r Q).
Local Notation ch:=(F.torus_chart S Q fc).
Local Notation geo:=(G.realize S Q fc X).
Definition exact_incidence (a b:G.faces S X)(p:geo a=geo b):
 merely {m:G.sides S X & a=G.splice S X m b}.
Proof.
 pose (e:=C.total_chart l r Q).
 pose (v:=fun a=>C.cocycle src tgt X (G.raw S Q fc X a)).
 assert (pg:v a=v b).
 { apply path_forall;intro x. exact(ap (v a) (eisretr e x)^ @ apD10 p (e^-1 x) @ ap (v b) (eisretr e x)). }
 destruct (C.path_gauge src tgt X _ _ pg) as [u [z h]].
 pose proof (C.dimension_null 1 _ df Y cl z) as nz.
 pose (tf:=fun t (x:FlagCells.flag_graph(S t))=>Q t (pushl x)).
 pose proof (G.G.complete _ _ _ _ tf Y dv cl u) as nw.
 strip_truncations. destruct nw as [w ru]. destruct nz,ru.
 pose (m:=fun e:G.B.edge_indices S=>fun q:Circle=>w e.1 e.2 (ec e q)).
 assert (r0:G.ew S Q ec X m=w).
 { apply path_forall;intro t;apply path_forall;intro e0;apply path_forall;intro q.
   exact(ap (w t e0) (eisretr (ec(t;e0)) q)). }
 pose proof (G.B.choose ff (G.boundary_value S Q ori fc ec fo eo X m)) as hv. strip_truncations.
 apply tr. exists m. apply path_forall;intro d;apply path_forall;intro q.
 apply wave_faithful;intro t. change (P.value (a d) (t,q) = P.wave (G.differential S X m d q @ b d q) t).
 refine ((G.raw_beta S Q fc X a d (t,q))^ @ (concat_p1 _)^ @ h(ch(d,(t,q))) @ _).
 refine (concat2 _ (G.raw_beta S Q fc X b d(t,q)) @ (P.wave_sum _ _ t)^).
 refine (_ @ hv d(t,q)). unfold G.field. rewrite r0. reflexivity.
Defined.
End Boundaries.
End ExactIncidence.
