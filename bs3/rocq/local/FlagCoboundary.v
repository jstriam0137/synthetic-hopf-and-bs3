From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Colimits Require Import Pushout Coeq.
From HoTT.Spaces.Finite Require Import Finite.
From HoTT.Spaces Require Import Circle.
From HoTT.Algebra.AbGroups Require Import AbelianGroup.
From HoTT.Homotopy Require Import EMSpace.
Require Import FlagCells FlagDimension MarkedDimension OrbitDimension.
Require BoundaryCochains FlagTopCochains GraphCochains EdgeCoefficients TorusClass.
Local Open Scope path_scope.
Local Open Scope pointed_scope.
Module FlagCoboundary.
Module C:=BoundaryCochains.BoundaryCochains.
Module F:=FlagTopCochains.FlagTopCochains.
Module G:=GraphCochains.GraphCochains.
Module E:=EdgeCoefficients.EdgeCoefficients.
Module T:=TorusClass.TorusClass.
Local Definition choose `{Univalence} {I:Type}(fin:Finite I){P:I->Type}
 (w:forall i,merely(P i)):merely(forall i,P i) :=
 @center _ (@finite_sections_connected _ _ fin (-1) P (fun i=>contr_inhabited_hprop _ (w i))).

Section Flags.
Context `{Univalence}{I:Type}(P:I->FlagPresentation)(Q:forall i,flag_realization(P i)->Type)(A:AbGroup).
Local Notation Y:=K(A,3).
Local Notation B:=(F.boundary P Q).
Local Notation src:=(C.source (F.l P) (F.r P) Q).
Local Notation tgt:=(C.target (F.l P) (F.r P) Q).
Definition edge_indices:={i:I & flag_edge (P i)}.
Local Definition q (i:I)(x:FlagCells.flag_graph(P i)):=Q i (pushl x).
Local Definition Qedge (u:edge_indices):=q u.1 (coeq(flag_tgt (P u.1) u.2)).
Definition edge_charts:=forall u,Circle<~>Qedge u.
Local Notation flags:=(F.regions P).
Context (fc:F.region_charts P Q)(ec:edge_charts).
Local Definition fchart:=F.torus_chart P Q fc.
Local Definition raw:=F.raw P Q A fc.
Local Definition coeff (k:B->loops Y)(i:flags):A := T.coefficient A (fun z=>k(fchart(i,z))).
Local Definition check (a:flags->A)(i:flags):coeff(raw a)i=a i.
Proof.
 refine (_ @ T.coefficient_single A (a i)).
 apply (ap (T.coefficient A)),path_forall. intro z.
 exact (ap (fun x=>T.single A (a(fst x)) (snd x)) (eissect fchart (i,z))).
Defined.
Local Definition recover (ff:Finite flags)(k:B->loops Y):merely(raw (coeff k)=k).
Proof.
 pose (d:=fun i:flags=>fun z:T.torus=>k(fchart(i,z))).
 pose proof (choose ff (fun i=>T.normalization A (d i))) as n. strip_truncations.
 apply tr,path_forall. intro b. pose (w:=fchart^-1 b).
 refine (apD10 (n(fst w)) (snd w) @ _).
 refine (ap (k o fchart) _ @ ap k (eisretr fchart b)).
 change ((fst w,snd w)=w). destruct w;reflexivity.
Defined.

Local Definition arrows:=G.edges (fun t=>flag_edge(P t)) (fun t=>flag_vertex(P t)) (fun t=>flag_src(P t)) (fun t=>flag_tgt(P t)) q (loops Y).
Local Definition field:=G.realize (fun t=>flag_edge(P t)) (fun t=>flag_vertex(P t)) (fun t=>flag_src(P t)) (fun t=>flag_tgt(P t)) q (loops Y).
Local Definition weights (a:edge_indices->A):arrows:=fun i e x=>E.single A (a (i;e)) ((ec(i;e))^-1 x).
Local Definition canonical (ef:Finite edge_indices)(w:arrows):merely {a:edge_indices->A & weights a=w}.
Proof.
 pose (d:=fun i:edge_indices=>fun x:Circle=>w i.1 i.2 (ec i x)).
 pose (a:=fun i=>E.coefficient A (d i)).
 pose proof (choose ef (fun i=>E.normalization A (d i))) as n. strip_truncations.
 apply tr. exists a. apply path_forall. intro i. apply path_forall. intro e. apply path_forall. intro x.
 exact (apD10 (n(i;e)) ((ec(i;e))^-1 x) @ ap (w i e) (eisretr (ec(i;e)) x)).
Defined.
Definition add_edge (w:edge_indices->A)(b:flags->A):flags->A :=
 coeff (fun e=>field (weights w) (src e) @ raw b e).
Context (dv:dimension_at_most 1 (corner_frames P Q))(df:dimension_at_most 1 (face_frames P Q))
 (ef:Finite edge_indices)(ff:Finite flags).
Definition exact_relations (a b:flags->A):
 merely (F.realize P Q A fc a=F.realize P Q A fc b) <->
 merely {w:edge_indices->A & a=add_edge w b}.
Proof.
 split.
 - intro m. strip_truncations. destruct (fst (F.complete_relation P Q A fc a b) m) as [u [v h]].
   pose proof (C.dimension_null 1 _ df (loops Y) (isconnected_equiv' (Tr 1) _ (pointed_equiv_equiv (pequiv_loops_em_em A 2)) (isconnected_em 1)) v) as p.
   pose proof (G.complete _ _ _ _ q (loops Y) dv
    (isconnected_equiv' (Tr 1) _ (pointed_equiv_equiv (pequiv_loops_em_em A 2)) (isconnected_em 1)) u) as n.
   strip_truncations. destruct n as [w r]. pose proof (canonical ef w) as z. strip_truncations. destruct z as [c s].
   destruct p,r,s. apply tr. exists c. apply path_forall. intro i.
   refine ((check a i)^ @ ap (fun k=>coeff k i) _). apply path_forall. intro e.
   exact ((concat_p1 _)^ @ h e).
 - intro m. strip_truncations. destruct m as [w p]. destruct p^.
   pose proof (recover ff (fun e=>field (weights w) (src e) @ raw b e)) as z. strip_truncations.
   apply tr, (snd (F.complete_relation P Q A fc _ _)).
   exists (field (weights w)),(fun _=>1). intro e. exact (concat_p1 _ @ apD10 z e).
Defined.
End Flags.
End FlagCoboundary.
