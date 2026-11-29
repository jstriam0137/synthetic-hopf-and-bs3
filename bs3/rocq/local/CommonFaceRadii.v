From HoTT Require Import Basics Types Truncations.
From HoTT.Colimits Require Import Coeq.
From HoTT.Homotopy Require Import Join.
From HoTT.Spaces Require Import Circle.
Require ThreeRayConeData FlagMarkedBoundary.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CommonFaceRadii.
Import ThreeRaySegments.ThreeRaySegments.
Local Notation permits:=ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Local Notation tag:=ThreeRayConeData.ThreeRayConeData.tag.
Local Notation wire:=ThreeRayConeData.ThreeRayConeData.wire.
Local Notation node:=ThreeRayConeData.ThreeRayConeData.node.
Local Notation segment_image:=ThreeRayConeData.ThreeRayConeData.segment_image.
Local Notation radial:=ThreeRayConeData.ThreeRayConeData.radial.
Local Notation shared:=ThreeRayConeData.ThreeRayConeData.shared.
Local Notation outer_seg:=OuterConeContraction.OuterConeContraction.segment.
Local Notation src:=FlagMarkedBoundary.FlagMarkedBoundary.src.
Local Notation tgt:=FlagMarkedBoundary.FlagMarkedBoundary.tgt.
Local Notation forget:=FlagMarkedBoundary.FlagMarkedBoundary.forget.
Section Graph.
Context `{Funext}{N A D V E:Type}{hA:IsHSet A}{hD:IsHSet D}
 (l r:E->V)(color:V->labels N A D)(adj:forall e,adjacent(color(l e))(color(r e)))
 (a:A)(d:D).
Definition marked (v:V):=(permits (inl a) (color v)*permits (inr d) (color v))%type.
Let yes (e:E)(u:marked(l e))(v:marked(r e)):=Unit.
Let left:=src l r marked yes.
Let right:=tgt l r marked yes.
Let erase:=forget l r marked yes.
Let graph:=@Coeq_rec E V l r (space N A D) (ray o color) (fun e=>segment _ _ (adj e)).
Let c (z:sig marked):=color z.1.
Let ax (z:sig marked):=fst z.2.
Let di (z:sig marked):=snd z.2.
Let adj' (e:{e:E & {x:marked (l e) & {y:marked(r e) & Unit}}}):=adj e.1.
Let graph_node (v:sig marked):=node (c v).
Let graph_edge (e:{e:E & {x:marked (l e) & {y:marked(r e) & Unit}}}):
 ap (graph o erase) (cglue e) @ graph_node(right e)
 =graph_node(left e) @ outer_seg (tag(c(left e))) (tag(c(right e))) (wire _ _ (adj' e)).
Proof.
 refine (whiskerR (ap_compose erase graph _ @ ap (ap graph) (FlagMarkedBoundary.FlagMarkedBoundary.dart l r marked yes e)
   @ @Coeq_rec_beta_cglue _ _ l r _ (ray o color) (fun e=>segment _ _ (adj e)) e.1) _ @ _).
 exact (segment_image _ _ (adj' e)).
Defined.
Definition axial:=radial left right c adj' (graph o erase) graph_node graph_edge (inl a) ax.
Definition diagonal:=radial left right c adj' (graph o erase) graph_node graph_edge (inr d) di.
Definition change_center (one:IsTrunc 1 (Join A D)) (z:Coeq left right):
 axial z @ ap (@joinr N (Join A D)) (jglue a d)=diagonal z :=
 shared left right c adj' (graph o erase) graph_node graph_edge one a d ax di z.

Section Face.
Context (i j k:E)(p:l i=l k)(q:r i=l j)(h:r j=r k)
 (x:marked(l i))(y:marked(r i))(z:marked(r j)).
Let rim:=FlagMarkedBoundary.FlagMarkedBoundary.boundary l r marked yes i j k p q h x y z tt tt tt.
Let agreement:=FlagMarkedBoundary.FlagMarkedBoundary.boundary_agreement l r marked yes i j k p q h x y z tt tt tt.
Definition axial_boundary (t:Circle):=ap graph (agreement t)^ @ axial(rim t).
Definition diagonal_boundary (t:Circle):=ap graph (agreement t)^ @ diagonal(rim t).
Definition shared_boundary (one:IsTrunc 1 (Join A D)) (t:Circle):
 axial_boundary t @ ap (@joinr N (Join A D)) (jglue a d)=diagonal_boundary t :=
 concat_pp_p _ _ _ @ whiskerL _ (change_center one (rim t)).
End Face.
End Graph.
Definition in_chamber {N A D}(n:N)(a:A)(d:D)(x:labels N A D)(b:bound n a d x):
 (permits (inl a) x*permits(inr d) x)%type.
Proof. destruct x as [v|[u|w]];[exact (tt,tt)|exact (b,tt)|exact (tt,b)]. Defined.
End CommonFaceRadii.
