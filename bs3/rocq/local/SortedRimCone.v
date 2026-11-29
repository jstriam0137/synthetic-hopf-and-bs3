From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
Require StrictGraphView SortedGraphRadii SortedRimGeometry CoproductConeRestriction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SortedRimCone.
Local Notation lift_edge:=ConeBoundaryRestriction.ConeBoundaryRestriction.whisker_edge.
Definition twice {X Y B T:Type}(g:X->Y)(k:Y->B)(f:B->T){x y:X}(p:x=y)
 (q:g x=g y)(u:ap g p=q)(r:k(g x)=k(g y))(v:ap k q=r)
 {a b:T}(left:f(k(g x))=a)(right:f(k(g y))=b)(s:a=b)(e:ap f r @ right=left @ s):
 lift_edge g (f o k) p q u left right s (lift_edge k f q r v left right s e)
 =lift_edge (k o g) f p r (ap_compose g k p @ ap (ap k) u @ v) left right s e.
Proof. destruct u,v,p,right. unfold ConeBoundaryRestriction.ConeBoundaryRestriction.whisker_edge.
 exact (concat_1p _). Defined.
Local Notation Gstart:=CapGluing.CapGluing.start.
Local Notation Gfinish:=CapGluing.CapGluing.finish.
Local Notation otag:=ThreeRayConeData.ThreeRayConeData.tag.
Local Notation owire:=ThreeRayConeData.ThreeRayConeData.wire.
Local Notation oray:=OuterConeContraction.OuterConeContraction.ray.
Local Notation oseg:=OuterConeContraction.OuterConeContraction.segment.
Local Notation section:=OuterConeContraction.OuterConeContraction.section.
Import ThreeRaySegments.ThreeRaySegments.
Section Cap.
Context `{Funext}{S V E N A D:Type}{hA:IsHSet A}{hD:IsHSet D}(l r:E->V)
 (X Z:S->Type)(a b:forall s,Z s->V+X s).
Let L:=Gstart l (CapGluing.CapGluing.global_a X Z a).
Let R:=Gfinish r (CapGluing.CapGluing.global_b X Z b).
Local Notation incl:=(CapGluing.CapGluing.include_cap_graph l r X Z a b).
Local Notation rim:=(SortedRimGeometry.SortedRimGeometry.rim l r X Z a b).
Local Notation part s:=(CapGluing.CapGluing.embed_equator l r (a s) (b s)).
Local Notation seam:=(SortedRimGeometry.SortedRimGeometry.included l r X Z a b).
Let object:=Coeq L R.
Context (one:IsTrunc 1 object).
Let k (u:V):object:=coeq(inl u).
Let w (e:E):k(l e)=k(r e):=cglue(inl e).
Let spec:=StrictGraphView.StrictGraphView.chart l r k w.
Definition direct:spec:=(rim;((fun _=>1);fun e=>@Coeq_rec_beta_cglue _ _ l r _ k w e)).
Let local_arc s e:=@cglue _ _ (Gstart l (a s)) (Gfinish r (b s)) (inl e).
Let bp s e:ap (part s) (cglue e)=local_arc s e:=Coeq_rec_beta_cglue _ _ _ e.
Let bi s e:ap (incl s) (local_arc s e)=w e:=
 CapGluing.CapGluing.boundary_edge l r X Z a b s (inl e).
Definition regional (s:S):spec:=(incl s o part s;((fun _=>1);fun e=>
 ap_compose (part s) (incl s) (cglue e) @ ap (ap (incl s)) (bp s e) @ bi s e)).
Context (tag:V+sig X->labels N A D)(adj:forall e,adjacent(tag(L e))(tag(R e)))
 (f:object->space N A D)(node:forall v,f(coeq v)=ray(tag v))
 (edge:forall e,ap f (cglue e) @ node (R e)=node (L e) @ segment _ _ (adj e)).
Definition tags (v:V):=otag(tag(inl v)).
Definition wires (e:E):=owire _ _ (adj(inl e)).
Let nodes (v:V):f(k v)=oray(tags v):=node(inl v) @ ThreeRayConeData.ThreeRayConeData.node _.
Let darts (e:E):ap f(w e) @ nodes(r e)=nodes(l e) @ oseg _ _ (wires e).
Proof.
 refine (concat_p_pp _ _ _ @ whiskerR (edge(inl e)) _ @ concat_pp_p _ _ _ @ _).
 exact (whiskerL _ (ThreeRayConeData.ThreeRayConeData.segment_image _ _ (adj(inl e))) @ concat_p_pp _ _ _).
Defined.
Let view:=StrictGraphView.StrictGraphView.image l r k w (oray o tags) (fun e=>oseg _ _ (wires e)) f nodes darts.
Definition global:=view direct.
Local Definition included_cmp (s:S)(z:Coeq l r):
 GraphConeCoordinates.GraphConeCoordinates.comparison l r (view (regional s)) global z=ap f (seam s z).
Proof.
 refine (StrictGraphView.StrictGraphView.natural l r k w _ _ f nodes darts (regional s) direct z @ _).
 apply (ap (ap f)). exact (@StrictGraphView.StrictGraphView.matches _ _ _ _ l r k w one
  (regional s) direct (seam s) (fun _=>1) z).
Defined.
Context (pole:S->A+D)(ok:forall s v,ThreeRayPolarRadius.ThreeRayPolarRadius.allowed (pole s) (tag(CapGluing.CapGluing.number_seed X s v))).
Let color s:=tag o CapGluing.CapGluing.number_seed X s.
Let inc s:=SortedGraphRadii.SortedGraphRadii.incident l r X Z a b tag adj s.
Let root s:=SortedGraphRadii.SortedGraphRadii.vertex l r X Z a b tag f node s.
Let wire_s s:=SortedGraphRadii.SortedGraphRadii.dart l r X Z a b tag adj f node edge s.
Let cone_s s:=ThreeRayConeData.ThreeRayConeData.cone (Gstart l (a s)) (Gfinish r (b s)) (color s) (inc s) (pole s) (ok s).
Definition cone (s:S):=ThreeRayConeData.ThreeRayConeData.cone l r (fun v=>tag(inl v)) (fun e=>adj(inl e)) (pole s) (fun v=>ok s (inl v)).
Local Notation small s:=(CoproductConeRestriction.CoproductConeRestriction.restricted l r (a s) (b s)
 (otag o color s) (fun e=>owire _ _ (inc s e)) (f o incl s) (root s) (wire_s s) (cone_s s)).
Definition fused (s:S):small s=GraphConeCoordinates.GraphConeCoordinates.radial l r tags wires (cone s) (view (regional s)).
Proof.
 apply (ap (fun e=>section l r tags wires (f o (incl s o part s)) nodes e (cone s))).
 apply path_forall. intro e.
 exact (twice (part s) (incl s) f (cglue e) (local_arc s e) (bp s e) (w e) (bi s e) _ _ _ (darts e)).
Defined.
Let radial:=SortedGraphRadii.SortedGraphRadii.radial l r X Z a b tag adj f node edge pole ok.
Definition transfers (s:S)(z:Coeq l r):
 ap f (seam s z)^ @ radial s (part s z)=GraphConeCoordinates.GraphConeCoordinates.radial l r tags wires (cone s) global z.
Proof.
 pose (h:=CoproductConeRestriction.CoproductConeRestriction.restrict l r (a s)(b s) (otag o color s)
  (fun e=>owire _ _ (inc s e)) (f o incl s) (root s) (wire_s s) (cone_s s)).
 refine (whiskerL _ (apD10 h z @ apD10 (fused s) z) @ _).
 refine (whiskerR (ap_V f _ @ ap inverse (included_cmp s z)^) _ @ _).
 apply moveR_Vp. exact (GraphConeCoordinates.GraphConeCoordinates.change l r tags wires (cone s) (view (regional s)) global z)^.
Defined.
End Cap.
End SortedRimCone.
