(** The circle chart read in two stages, with its coherent comparison on
    the path identifying each signed motion with a zigzag. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin.
Require CDNormalizerPoleChart CDCarrierDoubleRead CDNormalizerCarrierMarkings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierAxisComposition.
Import CDCarrierDoubleRead.CDCarrierDoubleRead.
Import CDCarrierColumnInduction.CDCarrierColumnInduction.
Section Composition.
Context {S T V:Type}(c:S->T)(f:T->V){x y z:S}(p:x=z)(q:y=z)
  {p0:c x=c z}{q0:c y=c z}(a:p0=ap c p)(b:q0=ap c q)
  {p1:f(c x)=f(c z)}{q1:f(c y)=f(c z)}(d:ap (f o c) p=p1)(e:ap (f o c) q=q1).
Let d0:ap f p0=p1:=(ap (ap f) a @ (ap_compose c f p)^) @ d.
Let e0:ap f q0=q1:=(ap (ap f) b @ (ap_compose c f q)^) @ e.
Context (m:ap f (p0@q0^)=p1@q1^)(em:m=pair f d0 e0).
Definition axis: C.chain c f (pair c a^ b^) m = pair (f o c) d e:=
 ap (C.chain c f (pair c a^ b^)) em @ pair_chain c f p q a^ b^ d0 e0 @
 ap011 (pair (f o c)) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.undo (ap f) a (ap_compose c f p) d) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.undo (ap f) b (ap_compose c f q) e).
End Composition.
Definition move {S T V:Type}(c:S->T)(f:T->V){x y:S}{l r:x=y}(j:l=r)
 {r0:c x=c y}{r1:f(c x)=f(c y)}(u:ap c r=r0)(m:ap f r0=r1)(v:ap (f o c) r=r1)
 (a:C.chain c f u m=v):
 ap (ap f) (ap (ap c) j @ u) @ m=(ap_compose c f l)^ @ (ap (ap (f o c)) j @ v).
Proof. destruct j,a,u,m,l. reflexivity. Defined.
Section Higher.
Context {S T V:Type}(c:S->T)(f:T->V){x y z:S}(l:x=y)(p:x=z)(q:y=z)(ij:l=p@q^)
  {p0:c x=c z}{q0:c y=c z}(a:p0=ap c p)(b:q0=ap c q)
  {p1:f(c x)=f(c z)}{q1:f(c y)=f(c z)}(d:ap (f o c) p=p1)(e:ap (f o c) q=q1).
Let d0:ap f p0=p1:=(ap (ap f) a @ (ap_compose c f p)^) @ d.
Let e0:ap f q0=q1:=(ap (ap f) b @ (ap_compose c f q)^) @ e.
Context (m:ap f (p0@q0^)=p1@q1^)(em:m=pair f d0 e0).
Local Notation pathpair:=CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path.
Let localVia:=(ap (ap c) ij @ pathpair c p q) @ ap011 (fun u v=>u@v^) a^ b^.
Let targetVia:=(ap (ap (f o c)) ij @ pathpair (f o c) p q) @ ap011 (fun u v=>u@v^) d e.
Definition motion:
 ap (ap f) localVia @ m= (ap_compose c f l)^ @ targetVia:=
 ap (fun v=>ap (ap f) v @ m) (concat_pp_p _ _ _) @
 move c f ij (pair c a^ b^) m (pair (f o c) d e) (axis c f p q a b d e m em) @
 ap (concat (ap_compose c f l)^) (concat_p_pp _ _ _).
Definition compatible:whiskerL (ap (ap f) localVia) em
 @ CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.compose_label c f l p q ij a b d e=motion.
Proof.
  unfold motion,localVia,targetVia in *. clear localVia targetVia. unfold d0,e0 in *. clear d0 e0.
  revert m em. refine (paths_ind_r _ _ _).
  revert p0 a. refine (paths_ind_r _ _ _). revert q0 b. refine (paths_ind_r _ _ _).
  destruct d,e. revert l ij. refine (paths_ind_r _ _ _). destruct p,q. reflexivity.
Defined.
End Higher.
Section Signed.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Let core:=(@joinl Q Unit).
Local Notation plane:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool).
Let localedge (i b:Bool):=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool i (joinl b).
Let le (i b:Bool):ap core (jglue i b)=localedge i b:=(CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool i b)^.
Let sphereedge (i b:Bool):=@jglue Bool Q i (joinl b).
Let se (i b:Bool):ap plane (jglue i b)=sphereedge i b:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool i b.
Let emb (k:Bool):=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.read_map Bool Bool k.
Definition signed_axis (k i j b:Bool):
 C.chain core (emb k) (CDNormalizerPoleChart.CDNormalizerPoleChart.axis core localedge le i j b) (CDNormalizerCarrierRead.CDNormalizerCarrierRead.mark k i j (joinl b))
 = CDNormalizerPoleChart.CDNormalizerPoleChart.axis plane sphereedge se i j b:=
 axis core (emb k) (jglue i b) (jglue j b) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool i b) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool j b)
 (se i b) (se j b) _ (CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.equator_mark k i j b).
Context `{Funext}(h:functor_join negb negb==idmap)(hh:forall i,h(joinl i)=zigzag (negb i) i i).
Definition via_axis (k i:Bool):
 ap (ap (emb k)) (CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.via h hh i) @ CDNormalizerCarrierRead.CDNormalizerCarrierRead.mark k (negb i) i (joinl i)=
 CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.left_mark Bool negb h Bool k i @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.via h hh i:=
 motion core (emb k) (h(joinl i)) (jglue (negb i) i) (jglue i i) (hh i)
  (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool (negb i) i) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool i i) (se (negb i) i) (se i i) _ (CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.equator_mark k (negb i) i i).
Definition carries (k i:Bool):CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.carries_via h hh k i=via_axis k i:=
 compatible core (emb k) (h(joinl i)) (jglue (negb i) i) (jglue i i) (hh i)
  (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool (negb i) i) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool i i) (se (negb i) i) (se i i) _ (CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.equator_mark k (negb i) i i).
End Signed.
End CDCarrierAxisComposition.
