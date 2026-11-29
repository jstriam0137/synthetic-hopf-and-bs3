From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
From HoTT.Colimits Require Import Coeq.
Require ConeBoundaryRestriction MeridianConeRules MixedPolarMeridian GraphConeCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module EquatorialMeridianCone.
Local Notation ray:=OuterConeContraction.OuterConeContraction.ray.
Local Notation segment:=OuterConeContraction.OuterConeContraction.segment.
Local Notation wire:=OuterConeContraction.OuterConeContraction.wire.
Local Notation chart:=OuterConeContraction.OuterConeContraction.chart.
Local Notation radius:=OuterConeContraction.OuterConeContraction.radius.
Local Notation permits:=OuterConeContraction.OuterConeContraction.permits.
Local Notation walk:=OuterConeContraction.OuterConeContraction.walk.
Local Notation rule:=MeridianConeRules.MeridianConeRules.rule.
Local Notation adjust:=MeridianConeRules.MeridianConeRules.adjust.
Local Notation label_edge:=MeridianConeRules.MeridianConeRules.label_edge.
Local Notation backwards:=MeridianConeRules.MeridianConeRules.backwards.
Local Notation edge_path:=ConeBoundaryRestriction.ConeBoundaryRestriction.edge_path.
Local Notation mixed:=MixedPolarMeridian.MixedPolarMeridian.path.
(** The inner angular map may be any nullhomotopic map into Q. Its
    nullhomotopy selects a meridian from every normal or angular vertex. *)
Section Rim.
Context {N U Q:Type}(v:U->Q)(q:Q)(m:forall u,v u=q).
Let F:=functor_join (idmap:N->N) v.
Let M:=@mixed N U Q v q m.
Definition tag:=functor_sum (idmap:N->N) v.
Definition vertex (x:N+U):F(ray x)=ray(tag x).
Proof. destruct x;reflexivity. Defined.
Definition line (x y:N+U):wire x y->wire(tag x)(tag y).
Proof. destruct x,y;[exact idmap|exact idmap|exact idmap|exact (ap v)]. Defined.
Definition weights(x:N+U):chart q (tag x).
Proof. destruct x;[exact tt|apply m]. Defined.
Definition laws(x y:N+U)(e:wire x y):permits q _ _ (line x y e) (weights x) (weights y).
Proof. destruct x as [n|i],y as [k|j];[exact tt|exact tt|exact tt|]. destruct e. apply concat_1p. Defined.
Definition vertices (x:N+U):M(ray x)=vertex x @ radius q (tag x) (weights x).
Proof. destruct x;apply inverse,concat_1p. Defined.
Let beta n u:=functor_join_beta_jglue (idmap:N->N) v n u.
Definition edge (x y:N+U)(e:wire x y):ap F (segment x y e) @ vertex y
 =vertex x @ segment (tag x) (tag y) (line x y e).
Proof.
 destruct x as [n|i],y as [k|j].
 - destruct e. exact (label_edge F (idpath (joinl n)) 1).
 - exact (label_edge F (jglue n j) (beta n j)).
 - exact (label_edge F (jglue k i)^ (backwards F (jglue k i) (beta k i))).
 - destruct e. exact (label_edge F (idpath (joinr i)) 1).
Defined.
Local Definition mu_beta n u:
 apD M (jglue n u)=rule F (jglue n u) (jglue n q) (ap joinr (m u))
  (whiskerR (beta n u) _ @ triangle_v n (m u)).
Proof. unfold M, mixed. exact (Join_ind_beta_jglue _ _ _ _ n u). Defined.
Local Definition across (n:N) u (p:v u=q):
 triangle_v n p=walk q (inl n) (inr(v u)) tt tt p tt.
Proof. destruct p. reflexivity. Defined.
Local Definition back (n:N) u (p:v u=q):
 MeridianConeRules.MeridianConeRules.reverse (jglue n (v u)) (ap joinr p) (jglue n q) (triangle_v n p)
 =walk q (inr(v u)) (inl n) tt p tt tt.
Proof. destruct p. apply MeridianConeRules.MeridianConeRules.inverse_unit. Defined.
Local Definition angular (u:U)(p:v u=q):
 (concat_1p (@ap Q (Join N Q) joinr _ _ p))
 =walk q (inr(v u)) (inr(v u)) 1 p p (concat_1p p).
Proof. destruct p. reflexivity. Defined.
(** A spoke may occur in either direction. The reverse rule uses the
    inverse of the forward dependent computation, including its edge law. *)
Definition edge_rule (x y:N+U)(e:wire x y):
 apD M (segment x y e)
 =adjust F (segment x y e) (vertices x) (vertices y)
 (edge_path F (segment x y e) (vertex x) (vertex y) _
 (radius q _ (weights x)) (radius q _ (weights y)) (edge x y e)
 (walk q _ _ (line x y e) _ _ (laws x y e))).
Proof.
 destruct x as [n|i],y as [k|j].
 - destruct e. exact (MeridianConeRules.MeridianConeRules.stationary F (x:=joinl n) (target:=joinr q) (jglue n q)).
 - refine (mu_beta n j @ MeridianConeRules.MeridianConeRules.canonical F (jglue n j) (beta n j) _ _ (triangle_v n (m j)) @ _).
   exact (ap (fun w=>adjust F (jglue n j) (vertices(inl n)) (vertices(inr j))
    (edge_path F _ _ _ _ _ _ (edge _ _ e) w)) (across n j (m j))).
 - refine (MeridianConeRules.MeridianConeRules.inverse_rule F M (jglue k i) (beta k i)
    (triangle_v k (m i)) (mu_beta k i) @ _).
   refine (MeridianConeRules.MeridianConeRules.canonical F (jglue k i)^ (backwards F _ (beta k i)) _ _ _ @ _).
   exact (ap (fun w=>adjust F (jglue k i)^ (vertices(inr i)) (vertices(inl k))
    (edge_path F _ _ _ _ _ _ (edge _ _ e) w)) (back k i (m i))).
 - destruct e. refine (MeridianConeRules.MeridianConeRules.stationary F (x:=joinr i) (target:=joinr q) (ap (@joinr N Q) (m i)) @ _).
   exact (ap (fun w=>adjust F 1 (vertices(inr i)) (vertices(inr i))
    (edge_path F _ _ _ _ _ _ (edge (inr i) (inr i) 1) w)) (angular i (m i))).
Defined.
Section Graph.
Context {V E:Type}(l r:E->V)(labels:V->N+U)(w:forall e,wire(labels(l e))(labels(r e))).
Let nodes:=ray o labels.
Let arcs (e:E):=segment _ _ (w e).
Definition draw:=@Coeq_rec E V l r (Join N U) nodes arcs.
Let dart (e:E):ap draw (cglue e)=arcs e:=Coeq_rec_beta_cglue _ nodes arcs e.
Let tags:=tag o labels.
Let wires (e:E):=line _ _ (w e).
Let cone:OuterConeContraction.OuterConeContraction.cones l r tags wires:=
 (q;((fun z=>weights(labels z));fun e=>laws _ _ (w e))).
Let nodal z:=vertex(labels z).
Let crosses (e:E):ap (F o draw) (cglue e) @ nodal (r e)=nodal(l e) @ segment _ _ (wires e)
 := ConeBoundaryRestriction.ConeBoundaryRestriction.whisker_edge draw F (cglue e) (arcs e) (dart e) _ _ _ (edge _ _ (w e)).
Let sec:=OuterConeContraction.OuterConeContraction.section l r tags wires (F o draw) nodal crosses cone.
Definition restrict :forall z,M(draw z)=sec z.
Proof.
 snapply Coeq_ind.
 - intro z. exact (vertices (labels z)).
 - intro e. apply (@MeridianConeRules.MeridianConeRules.homotopy_edge _ _ (M o draw) sec
     _ _ (cglue e) (vertices(labels(l e))) (vertices(labels(r e)))).
   refine (ConeBoundaryRestriction.ConeBoundaryRestriction.apD_over draw _ M (cglue e) (arcs e) (dart e) @ _).
   refine (whiskerL _ (edge_rule _ _ (w e)) @ _).
   refine (MeridianConeRules.MeridianConeRules.sub_adjust draw _ (cglue e) (arcs e) (dart e) _ _ _ @ _).
   apply (ap (fun z=>ap (transport (fun x=>F(draw x)=joinr q) (cglue e)) (vertices(labels(l e))) @ z @ (vertices(labels(r e)))^)).
   refine (ConeBoundaryRestriction.ConeBoundaryRestriction.pull_step draw F (cglue e) (arcs e) (dart e)
     (vertex(labels(l e))) (vertex(labels(r e))) _ _ _ (edge _ _ (w e)) _ @ _).
   exact (ConeBoundaryRestriction.ConeBoundaryRestriction.section_beta l r tags wires (F o draw) nodal crosses cone e)^.
Defined.
Definition at_node (z:V):restrict(coeq z)=vertices(labels z):=1.
Local Definition along {X Y:Type}(f:X->Y){t:Y}(h:forall x,f x=t){x y:X}(e:x=y):
 ap f e @ h y=h x.
Proof. destruct e. apply concat_1p. Defined.
Definition for_read (read:Coeq l r->Join N U)(agree:read==draw)(z:Coeq l r):
 ap F (agree z) @ sec z=M(read z):=
 whiskerL _ (restrict z)^ @ along F M (agree z).
(** The vertex and edge data of a physical drawing determine the rim
    comparison. It is independent of the chosen center and radii. *)
Section Comparison.
Context `{Funext}.
Local Notation spec:=(GraphConeCoordinates.GraphConeCoordinates.data l r (ray o tags)
   (fun e=>segment (tags(l e)) (tags(r e)) (wires e))).
Definition normalized:spec:=(F o draw;(nodal;crosses)).
Context (physical:spec)(read:Coeq l r->Join N U)(agrees:read==draw).
Let bridge:=GraphConeCoordinates.GraphConeCoordinates.comparison l r physical normalized.
Definition compare z:physical.1 z=F(read z):=bridge z @ (ap F (agrees z))^.
Local Definition cancel_radius {Y}{a b c d:Y}(h:a=b)(p:c=b)(k:b=d):(h @ p^) @ (p @ k)=h @ k.
Proof. destruct h,p,k. reflexivity. Defined.
Definition compares_radial (z:Coeq l r):compare z @ M(read z)
 = GraphConeCoordinates.GraphConeCoordinates.radial l r tags wires cone physical z:=
 whiskerL _ (for_read read agrees z)^ @ cancel_radius (bridge z) (ap F (agrees z)) (sec z)
 @ GraphConeCoordinates.GraphConeCoordinates.change l r tags wires cone physical normalized z.
Definition compares_node (u:V):
 (compare (coeq u) @ ap F (agrees(coeq u))) @ vertex(labels u)=physical.2.1 u:=
 whiskerR (concat_pV_p _ _) _ @ GraphConeCoordinates.GraphConeCoordinates.at_node l r physical normalized u.
End Comparison.
End Graph.
End Rim.
End EquatorialMeridianCone.
