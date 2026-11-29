From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Colimits Require Import Coeq.
Require ThreeRayPolarRadius OuterConeContraction.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module ThreeRayConeData.
Import ThreeRaySegments.ThreeRaySegments.
Local Notation oc_ray := OuterConeContraction.OuterConeContraction.ray.
Local Notation oc_seg := OuterConeContraction.OuterConeContraction.segment.
Local Notation oc_wire := OuterConeContraction.OuterConeContraction.wire.
Local Notation oc_data := OuterConeContraction.OuterConeContraction.chart.
Local Notation oc_ok := OuterConeContraction.OuterConeContraction.permits.
Local Notation oc_cone := OuterConeContraction.OuterConeContraction.cones.
Local Notation oc_follow := OuterConeContraction.OuterConeContraction.follows.
Local Notation allowed := ThreeRayPolarRadius.ThreeRayPolarRadius.allowed.
Section Rays.
Context {N A D:Type}.
Definition angle (p:A+D):Join A D:=match p with inl a=>joinl a|inr d=>joinr d end.
Definition tag (z:labels N A D):N+Join A D:=functor_sum idmap angle z.
Definition node (z:labels N A D):ray z=oc_ray(tag z).
Proof. destruct z as [n|[a|d]];reflexivity. Defined.
Definition wire (x y:labels N A D):adjacent x y->oc_wire (tag x) (tag y).
Proof.
 destruct x as [n|[a|d]],y as [m|[b|j]];cbn;try exact idmap.
 - exact (ap joinl).
 - exact (fun _=>jglue a j).
 - exact (fun _=>(jglue b d)^).
 - exact (ap joinr).
Defined.
Definition segment_image (x y:labels N A D)(e:adjacent x y):
 segment x y e @ node y=node x @ oc_seg (tag x) (tag y) (wire x y e).
Proof.
 destruct x as [n|[a|d]],y as [m|[b|j]];cbn;try exact (concat_p1 _ @ (concat_1p _)^).
 all: destruct e;reflexivity.
Defined.
Definition weight (p:A+D)(x:labels N A D):allowed p x->oc_data (angle p) (tag x).
Proof.
 destruct p as [a|d],x as [n|[t|u]];cbn.
 - exact idmap.
 - exact (ap joinl).
 - exact (fun _=>(jglue a u)^).
 - exact idmap.
 - exact (fun _=>jglue t d).
 - exact (ap joinr).
Defined.
Definition lawful {hA:IsHSet A}{hD:IsHSet D}(p:A+D)(x y:labels N A D)(e:adjacent x y)(u:allowed p x)(v:allowed p y):
 oc_ok (angle p) (tag x) (tag y) (wire x y e) (weight p x u) (weight p y v).
Proof.
 destruct p as [aa|dd],x as [n|[a|d]],y as [m|[b|j]];cbn in *;try exact tt.
 - destruct e. destruct u. assert (z:v=1) by apply path_ishprop. destruct z^. reflexivity.
 - destruct u. apply concat_pV.
 - destruct v. apply concat_p1.
 - destruct e. apply concat_1p.
 - destruct e. apply concat_1p.
 - destruct v. apply concat_p1.
 - destruct u. apply concat_Vp.
 - destruct e. destruct u. assert (z:v=1) by apply path_ishprop. destruct z^. reflexivity.
Defined.
Definition follows (a:A)(d:D)(x:labels N A D)(ax:allowed (inl a) x)(di:allowed (inr d) x):
 oc_follow (jglue a d) (tag x) (weight (inl a) x ax) (weight (inr d) x di).
Proof. destruct x as [n|[b|j]];cbn in *;[exact tt|destruct ax;apply concat_1p|destruct di;apply concat_Vp]. Defined.
End Rays.

Section Region.
Context `{Funext}{N A D V E:Type} {hA:IsHSet A}{hD:IsHSet D}
 (l r:E->V)(colors:V->labels N A D)(adj:forall e,adjacent (colors(l e)) (colors(r e))).
Local Notation tags := (tag o colors).
Local Notation wires := (fun e=>wire (colors(l e)) (colors(r e)) (adj e)).
Definition cone (p:A+D)(ok:forall v,allowed p (colors v)):oc_cone l r tags wires:=
 (angle p;(fun v=>weight p (colors v) (ok v);fun e=>lawful p _ _ (adj e) (ok(l e)) (ok(r e)))).
Context (f:Coeq l r->space N A D)(vertices:forall v,f(coeq v)=oc_ray(tags v))
 (darts:forall e,ap f (cglue e) @ vertices(r e)=vertices(l e) @ oc_seg (tags(l e)) (tags(r e)) (wires e)).
Local Notation sec := (OuterConeContraction.OuterConeContraction.section l r tags wires f vertices darts).
Definition radial (p:A+D)(ok:forall v,allowed p (colors v)) : forall z,f z=joinr(angle p):=sec (cone p ok).
Definition shared (one:IsTrunc 1 (Join A D))(a:A)(d:D)(aa:forall v,allowed (inl a) (colors v))(dd:forall v,allowed (inr d) (colors v)):
 forall z,radial (inl a) aa z @ ap joinr (jglue a d)=radial (inr d) dd z:=
 OuterConeContraction.OuterConeContraction.change l r tags wires f vertices darts one (cone (inl a) aa) (cone (inr d) dd) (jglue a d)
   (fun v=>follows a d (colors v) (aa v) (dd v)).
End Region.
End ThreeRayConeData.
