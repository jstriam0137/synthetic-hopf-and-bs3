From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require StrictGraphView ThreeRayConeData ThreeRayGraphRelabel.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ChamberEdgeTables.
Import ThreeRaySegments.ThreeRaySegments.
Local Notation otag:=ThreeRayConeData.ThreeRayConeData.tag.
Local Notation oray:=OuterConeContraction.OuterConeContraction.ray.
Local Notation oseg:=OuterConeContraction.OuterConeContraction.segment.
Local Notation owire:=ThreeRayConeData.ThreeRayConeData.wire.
Local Notation permitted:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Section Graph.
Context `{Funext}{V E N A D V' E':Type}
 {hN:IsHSet N}{hA:IsHSet A}{hD:IsHSet D}(l r:E->V)(color:V->labels N A D)
 (adj:forall e,adjacent(color(l e))(color(r e)))(l' r':E'->V').
Let graph:=@Coeq_rec _ _ l r _ (ray o color) (fun e=>segment _ _ (adj e)).
Definition ends (v:V'->V)(e:E'->E):=((v o l'==l o e)*(v o r'==r o e))%type.
Definition table:={v:V'->V & {e:E'->E & ends v e}}.
Definition same_table (hv:IsHSet V)(b c:table)(v:b.1==c.1)(e:b.2.1==c.2.1):b=c.
Proof.
 destruct b as [v0 [e0 [s0 t0]]], c as [v1 [e1 [s1 t1]]].
 cbn in v,e. destruct (path_forall _ _ v), (path_forall _ _ e).
 assert (ss:s0=s1) by apply path_ishprop. assert (tt:t0=t1) by apply path_ishprop.
 destruct ss,tt. reflexivity.
Defined.
Local Notation co := (@coeq E V l r).
Definition winding (b:table)(i:E'):co(b.1(l' i))=co(b.1(r' i)):=
 ap co ((fst b.2.2) i) @ cglue(b.2.1 i) @ ap co ((snd b.2.2) i)^.
Definition view(b:table):=StrictGraphView.StrictGraphView.chart l' r' (co o b.1) (winding b).
Local Notation near b := (ThreeRayGraphRelabel.ThreeRayGraphRelabel.adjacency l r color adj l' r' b.1 b.2.1 (fst b.2.2) (snd b.2.2)).
Local Notation tag b := (otag o color o b.1).
Local Notation wire b := (fun e=>owire _ _ (near b e)).
Definition step (b:table)(e:E'):
 ap graph (winding b e) @ ThreeRayConeData.ThreeRayConeData.node(color(b.1(r' e)))=
 ThreeRayConeData.ThreeRayConeData.node(color(b.1(l' e))) @ oseg _ _ (wire b e).
Proof.
 refine (whiskerR (ThreeRayGraphRelabel.ThreeRayGraphRelabel.read_edge l r color adj _ (fst b.2.2 e) (snd b.2.2 e)) _ @ _).
 exact (ThreeRayConeData.ThreeRayConeData.segment_image _ _ (near b e)).
Defined.
Definition interpretation (b:table)(v:view b):=
 StrictGraphView.StrictGraphView.image l' r' (co o b.1) (winding b) (oray o tag b)
 (fun e=>oseg _ _ (wire b e)) graph (fun x=>ThreeRayConeData.ThreeRayConeData.node(color (b.1 x))) (step b) v.
Definition full:={b:table & view b}.
Definition observer (b:full):Coeq l' r'->Coeq l r:=b.2.1.
Definition radius (b:full)(p:A+D)(ok:forall v,permitted p (color(b.1.1 v))):=
 GraphConeCoordinates.GraphConeCoordinates.radial l' r' (tag b.1) (wire b.1)
 (ThreeRayConeData.ThreeRayConeData.cone l' r' (color o b.1.1) (near b.1) p ok) (interpretation b.1 b.2).
Definition permit_prop (p:A+D)(v:labels N A D):IsHProp(permitted p v).
Proof. destruct p as [s|t],v as [n|[a|d]];exact _. Defined.
Definition route (b c:full)(eq:b.1=c.1):b=c.
Proof.
 refine (path_sigma' _ eq _). exact (@path_contr _ (StrictGraphView.StrictGraphView.unique l' r' _ _) _ _).
Defined.
Definition transports {b c:full}(h:b=c)(p q:A+D)(s:p=q)
 (left:forall v,permitted p (color(b.1.1 v)))(right:forall v,permitted q (color(c.1.1 v)))(z:Coeq l' r'):
 ap graph (ap10 (ap observer h) z) @ radius c q right z=
 radius b p left z @ ap (fun e=>@joinr N (Join A D)(ThreeRayConeData.ThreeRayConeData.angle e)) s.
Proof.
 destruct h,s. assert (a:left=right) by exact (path_forall _ _ (fun v=>@path_ishprop _ (permit_prop p _) _ _)).
 destruct a. exact (concat_1p _ @ (concat_p1 _)^).
Defined.
End Graph.
End ChamberEdgeTables.
