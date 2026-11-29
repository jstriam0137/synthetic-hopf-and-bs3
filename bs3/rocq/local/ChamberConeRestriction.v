From HoTT Require Import Basics Types.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require CompositeTableEdges.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberConeRestriction.
Module B:=ChamberEdgeTables.ChamberEdgeTables.
Module J:=CompositeTableEdges.CompositeTableEdges.
Module C:=ThreeRayConeData.ThreeRayConeData.
Module O:=OuterConeContraction.OuterConeContraction.
Module S:=StrictGraphView.StrictGraphView.
Module R:=ConeBoundaryRestriction.ConeBoundaryRestriction.
Module K:=ConeShiftedEdges.ConeShiftedEdges.
Module E:=ThreeRayGraphRelabel.ThreeRayGraphRelabel.
Import ThreeRaySegments.ThreeRaySegments.
Definition record {N Q Z:Type}(f:Z->Join N Q){a b:Z}(w:a=b)
 {x y:N+Q}(i:f a=O.ray x)(j:f b=O.ray y)(p:Q)(u:O.chart p x)(v:O.chart p y):=
 {s:O.wire x y & ((ap f w @ j=i @ O.segment x y s)*O.permits p x y s u v)%type}.
Definition pre {N Q X Y:Type}(g:X->Y)(f:Y->Join N Q){a b:X}(p:a=b)
 (q:g a=g b)(t:ap g p=q){x y:N+Q}(i:f(g a)=O.ray x)(j:f(g b)=O.ray y)
 (c:Q)(u:O.chart c x)(v:O.chart c y)(d:record f q i j c u v):record (f o g) p i j c u v:=
 (d.1;(R.whisker_edge g f p q t i j _ (fst d.2),snd d.2)).
Section Chamber.
Context `{Funext}{V0 E0 V1 E1 N A D:Type}{hA:IsHSet A}{hD:IsHSet D}
 (l r:E0->V0)(color:V0->labels N A D)(adj:forall e,adjacent(color(l e))(color(r e)))
 (u v:E1->V1)(b:B.table l r u v)(g:B.view l r u v b)(pole:A+D)
 (ok:forall z,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed pole (color(b.1 z))).
Let physical := @Coeq_rec _ _ l r _ (ray o color) (fun e=>segment _ _ (adj e)).
Let c:=color o b.1.
Let f:=physical o g.1.
Let tag:=C.tag o c.
Let near:=E.adjacency l r color adj u v b.1 b.2.1 (fst b.2.2) (snd b.2.2).
Let wire e:=C.wire _ _ (near e).
Let image:=B.interpretation l r color adj u v b g.
Let node:=image.2.1.
Let dart:=image.2.2.
Let cone:=C.cone u v c near pole ok.
Section Edge.
Context (e:E1){x y:V1}(i:x=u e)(j:y=v e).
Let path:=K.path u v e i j.
Let rw:=K.value u v tag wire e i j.
Let t:=J.source l r u v b e i.
Let t':=J.target l r u v b e j.
Let ne:=E.shifted l r color adj (b.2.1 e) t t'.
Let s:=C.wire _ _ ne.
Let w:=ap coeq t @ cglue(b.2.1 e) @ ap coeq t'^.
Let read:ap physical w @ C.node(c y)=C.node(c x) @ O.segment _ _ s:=
 whiskerR (E.read_edge l r color adj (b.2.1 e) t t') _ @ C.segment_image _ _ ne.
Let d:=S.edge physical g.1 path (g.2.1 x) (g.2.1 y) w (J.walk l r u v b g e i j) _ _ _ read.
Local Notation data:= (record f path (node x) (node y) (C.angle pole) (C.weight pole _ (ok x)) (C.weight pole _ (ok y))).
Definition shifted:data:=(rw;(K.diagram u v tag wire f node dart e i j,K.law u v tag wire cone e i j)).
Definition normalized:data:=(s;(d,C.lawful pole _ _ ne (ok x) (ok y))).
Definition same:shifted=normalized.
Proof.
 unfold shifted,normalized,d,read,w,s,ne,t,t',rw,path.
 clear d read w s ne t t' rw path.
 revert x i. refine (paths_ind_r (u e) _ _). revert y j. refine (paths_ind_r (v e) _ _).
 reflexivity.
Defined.
End Edge.
Section Restrict.
Context {V2 E2:Type}(m n:E2->V2)(t:B.table u v m n).
Let k:=functor_coeq t.2.1 t.1 (fst t.2.2) (snd t.2.2).
Let bt:=J.table l r u v m n b t.
Let gt:=J.chart l r u v m n b g t.
Let nt:=E.adjacency l r color adj m n bt.1 bt.2.1 (fst bt.2.2) (snd bt.2.2).
Let tag':=tag o t.1.
Let ww:=fun x=>C.weight pole _ (ok(t.1 x)).
Let data (z:E2):=record (f o k) (cglue z) (node(t.1(m z))) (node(t.1(n z))) (C.angle pole) (ww(m z)) (ww(n z)).
Let rule (z:E2):= K.route u v m n t.1 t.2.1 (fst t.2.2) (snd t.2.2) z.
Definition small (z:E2):data z:=pre k f (cglue z) _ (rule z) _ _ _ _ _
 (shifted (t.2.1 z) (fst t.2.2 z) (snd t.2.2 z)).
Definition new (z:E2):data z:=
 (C.wire _ _ (nt z);((B.interpretation l r color adj m n bt gt).2.2 z,
 C.lawful pole _ _ (nt z) (ok(t.1(m z))) (ok(t.1(n z))))).
Definition coincide (z:E2):small z=new z.
Proof.
 refine (ap (pre k f (cglue z) _ (rule z) _ _ _ _ _) (same _ _ _) @ _).
 apply (ap (fun d=>(C.wire _ _ (nt z);(d,C.lawful pole _ _ (nt z) (ok(t.1(m z))) (ok(t.1(n z))))) : data z)).
 exact (J.twice k g.1 physical (cglue z) _ (rule z) (g.2.1 _) (g.2.1 _) _
  (J.walk l r u v b g _ (fst t.2.2 z) (snd t.2.2 z)) _ _ _ _).
Defined.
Definition assemble (d:forall z,data z):forall z,f(k z)=joinr(C.angle pole):=
 O.section m n tag' (fun z=>(d z).1) (f o k) (node o t.1) (fun z=>fst (d z).2)
 (C.angle pole;(ww;fun z=>snd(d z).2)).
Definition restrict:
 (fun z=>B.radius l r color adj u v (b;g) pole ok (k z))
 = B.radius l r color adj m n (bt;gt) pole (ok o t.1).
Proof.
 refine (K.agrees u v tag wire f node dart cone m n t.1 t.2.1 (fst t.2.2) (snd t.2.2) @ _).
 exact (ap assemble (path_forall _ _ coincide)).
Defined.
End Restrict.
End Chamber.
End ChamberConeRestriction.
