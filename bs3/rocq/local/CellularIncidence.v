From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Coeq Pushout.
From HoTT.Spaces Require Import Circle.
From HoTT.Spaces.Finite Require Import Finite.
Require Import FlagCells FlagDimension OrbitDimension MarkedDimension.
Require TriangleIntegration OrientedSamples CirclePairing FlagTopCochains FlagCoboundary BoundaryCochains GraphCochains FrameOrientation.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module CellularIncidence.
Module F:=FlagTopCochains.FlagTopCochains.
Module B:=FlagCoboundary.FlagCoboundary.
Module C:=BoundaryCochains.BoundaryCochains.
Module G:=GraphCochains.GraphCochains.
Module T:=TriangleIntegration.TriangleIntegration.
Module O:=OrientedSamples.OrientedSamples.
Module P:=CirclePairing.CirclePairing.

Section Complex.
Context `{Univalence} {I:Type}(S:I->FlagPresentation)(Q:forall i,flag_realization (S i)->Type)
 (ori:forall t x,FrameOrientation.FrameOrientation.orientation (Q t x))
 (fc:F.region_charts S Q)(ec:B.edge_charts S Q)
 (fo:forall d:F.regions S,tr(fc d)=ori d.1 (pushr d.2))
 (eo:forall e:B.edge_indices S,tr(ec e)=ori e.1 (pushl(coeq(flag_tgt(S e.1)e.2))))
 (X:pType).
Local Notation Y:=(loops X).
Local Notation Z:=(loops Y).
Definition weight:=Circle->Z.
Definition faces:=F.regions S->weight.
Definition sides:=B.edge_indices S->weight.
Local Notation A:=(F.boundary S Q).
Local Notation src:=(C.source (F.l S) (F.r S) Q).
Local Notation tgt:=(C.target (F.l S) (F.r S) Q).
Local Notation chart:=(F.torus_chart S Q fc).
Local Definition raw (n:faces) (a:A):Y :=
 let z:=chart^-1 a in P.value (n(fst z)) (snd z).
Definition realize (n:faces):F.total S Q->X :=
 C.cocycle src tgt X (raw n) o C.total_chart (F.l S) (F.r S) Q.
Local Notation GE:=(fun t=>flag_edge(S t)).
Local Notation GV:=(fun t=>flag_vertex(S t)).
Local Notation gl:=(fun t=>flag_src(S t)).
Local Notation gr:=(fun t=>flag_tgt(S t)).
Local Notation gf:=(fun t (x:FlagCells.flag_graph(S t))=>Q t (pushl x)).
Local Definition ew (m:sides):G.edges GE GV gl gr gf Y:=fun t e u=>m(t;e)((ec(t;e))^-1 u).
Local Definition field (m:sides):=G.realize GE GV gl gr gf Y (ew m).
(** The two forward sides appear with a positive sign. The long side
    has the opposite sign for the standard ordering of a flag. *)
Definition differential (m:sides)(d:F.regions S)(q:Circle):Z:=
 m (d.1;flag_first (S d.1) d.2) q @ m(d.1;flag_last (S d.1) d.2) q @ (m(d.1;flag_long (S d.1) d.2) q)^.
Local Definition splice (m:sides)(n:faces)(d:F.regions S)(q:Circle):Z:=
 differential m d q @ n d q.
Local Definition boundary_value (m:sides)(d:F.regions S):merely (forall x:Circle*Circle,
  field m (src (chart (d,x)))=P.value (differential m d) x).
Proof.
 destruct d as [i d].
 pose proof (O.first S Q ori fc ec fo eo i d) as ha.
 pose proof (O.middle S Q ori fc ec fo eo i d) as hb.
 pose proof (O.last S Q ori fc ec fo eo i d) as hc.
 strip_truncations. apply tr. intros [theta q].
 pose (v:=fc(i;d) q). pose (h:=T.evaluate S Q Y (ew m) i d v).
 change (h theta=P.wave (differential m (i;d) q) theta).
 refine (P.wave_from_generator h _ 1 _ theta).
 rewrite concat_p1,concat_1p. 
 refine (T.generator S Q Y (ew m) i d v @ _).
 unfold differential. refine (concat2 (concat2 _ _) (ap inverse _)).
 - exact (ap (m(i;flag_first (S i) d)) (ha q)).
 - exact (ap (m(i;flag_last (S i) d)) (hb q)).
 - exact (ap (m(i;flag_long (S i) d)) (hc q)).
Defined.
Local Definition raw_beta (n:faces)(d:F.regions S)(z:Circle*Circle):
 raw n (chart(d,z))=P.value(n d) z :=
 ap (fun y=>P.value(n(fst y))(snd y)) (eissect chart (d,z)).
Definition add_boundary (ff:Finite (F.regions S))(m:sides)(n:faces):
 merely(realize (splice m n)=realize n).
Proof.
 pose proof (B.choose ff (boundary_value m)) as h. strip_truncations. apply tr.
 apply (ap (fun k=>k o C.total_chart (F.l S) (F.r S) Q)), C.gauge_path.
 exists (field m),(fun _=>1). equiv_intro (F.torus_chart S Q fc) u. destruct u as [d [theta q]].
 refine (concat_p1 _ @ raw_beta (splice m n) d (theta,q) @ _).
 refine (P.wave_sum (differential m d q) (n d q) theta @ _).
 exact (concat2 (h d (theta,q))^ (raw_beta n d (theta,q))^).
Defined.

Definition complete (dv:dimension_at_most 1 (corner_frames S Q))(de:dimension_at_most 1 (edge_frames S Q))
 (df:dimension_at_most 1 (face_frames S Q))(ff:Finite(F.regions S))
 (cx:IsConnected (Tr 2) X)(cl:IsConnected (Tr 1) Y)(g:F.total S Q->X):
 merely {n:faces & realize n=g}.
Proof.
 pose (e:=C.total_chart (F.l S) (F.r S) Q).
 pose proof (C.normalize src tgt X 
  (C.dimension_null 2 _ (F.skeleton_dimension S Q dv de) X cx)
  (C.dimension_null 2 _ (dimension_succ 1 _ df) X cx) (g o e^-1)) as z.
 strip_truncations. destruct z as [k pk].
 pose proof (B.choose ff (fun d=> P.all X cl (fun x=>k (chart (d,x))))) as n. strip_truncations.
 apply tr. exists (fun d=>(n d).1).
 assert (sr:raw (fun d=>(n d).1)=k).
 { apply path_forall. equiv_intro (F.torus_chart S Q fc) u. destruct u as [d x].
   exact (raw_beta _ d x @ apD10 (n d).2 x). }
 unfold realize. rewrite sr. apply path_forall. intro x.
 exact (apD10 pk (e x) @ ap g (eissect e x)).
Defined.
End Complex.
End CellularIncidence.
