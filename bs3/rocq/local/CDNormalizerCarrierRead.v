Require CDNormalizerCarrierColumns CDNormalizerColumnLongitude CDNormalizerColumnSquare CDNormalizerOuterColumns CDNormalizerProjectiveSweep.
(** Read an entire geometric outer column on a signed longitude,
    including the reflected inner endpoint. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin Homotopy.Suspension.
Require CDNormalizerCarrierLongitude.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCarrierRead.
Local Definition flatten {X:Type}{w x y z:X}{p p' p'':w=x}{q q' q'':y=z}{r r' r'':w=y}{s s' s'':x=z}
  (a:p=p')(b:q=q')(c:r=r')(d:s=s')(a':p'=p'')(b':q'=q'')(c':r'=r'')(d':s'=s'')(v:PathSquare p q r s):
  sq_GGGG (a@a') (b@b') (c@c') (d@d') v=sq_GGGG a' b' c' d' (sq_GGGG a b c d v).
Proof. destruct a,b,c,d,a',b',c',d'. reflexivity. Defined.
Definition mapped_back {A T V:Type}(f:T->V){x0 x1:A->T}{y z:T}
  {l:forall a,x0 a=x1 a}{p:forall a,x0 a=y}{q:forall a,x1 a=z}
  {y' z':V}(ey:f y=y')(ez:f z=z'){l' p' q'}
  (h:forall a,ap f (l a)=l' a)(j:forall a,ap f (p a)@ey=p' a)(k:forall a,ap f (q a)@ez=q' a)
  (c:CDNormalizerOuterColumns.CDNormalizerOuterColumns.column l p q)(a b:A):
  sq_GGGG (ap_V f (l a) @ ap inverse (h a)) (ap_V f (l b) @ ap inverse (h b))
    (CDNormalizerColumnSquare.CDNormalizerColumnSquare.pair_mark f ez _ _ (k a) (k b)) (CDNormalizerColumnSquare.CDNormalizerColumnSquare.pair_mark f ey _ _ (j a) (j b))
      (sq_ap f (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.read c a b)))=CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.read (CDNormalizerOuterColumns.CDNormalizerOuterColumns.moved f ey ez h j k c) a b).
Proof.
  refine (_ @ ap CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.mapped f ey ez h j k c a b)).
  refine (_ @ (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse_marks _ _ _ _ _)^).
  refine (_ @ ap (sq_GGGG _ _ _ _) (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse_map f (CDNormalizerColumnSquare.CDNormalizerColumnSquare.read c a b))).
  refine (_ @ flatten _ _ 1 1 _ _ _ _ _). rewrite !concat_1p. reflexivity.
Defined.
Section Geometry.
Context `{Funext}(h:functor_join negb negb==idmap).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation K:=(Join@{Set Set Set} Bool Unit).
Local Notation T:=(Susp@{Set} Unit).
Let m:=functor_join negb (idmap:Unit->Unit).
Let n:=functor_join negb (idmap:Bool->Bool).
Let core:=(@joinl Q Unit).
Let one_mark:=CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.rim Bool Bool.
Let e (k:Bool):=ltac:(let t:=type of (one_mark k true (joinl true)) in
  lazymatch t with @paths _ (ap ?f _ @ _) _=>exact f end).
Let ix (k:Bool):K->Q:=functor_join idmap (fun _:Unit=>k).
Let globe:=CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.restricts Bool negb h Bool.
Let physical:=ltac:(let t:=type of (globe true (joinl true)) in lazymatch t with _ = ?g _ _=>exact g end).
Let global:=ltac:(let t:=type of (globe true (joinl true)) in lazymatch t with ?g _ = _=>exact g end).
Let cross (k:Bool)(q:K):=ltac:(let t:=eval cbv beta zeta delta [physical CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.disk] in (physical k q) in
  lazymatch t with transport _ ?p _=>exact p end).
Let base (k:Bool)(q:K):=ltac:(let t:=eval cbv beta zeta delta [physical CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.disk] in (physical k q) in
  lazymatch t with transport _ _ ?d=>exact d end).
Let rim_point (k:Bool)(q:K):=ltac:(let t:=type of (one_mark k true q) in
  lazymatch t with @paths _ (_ @ ?v) _=>exact v end).
Let one_edge:=ltac:(let t:=type of (one_mark true true (joinl true)) in
  lazymatch t with @paths _ (ap _ (?f _ _) @ _) _=>exact f end).
Definition leg (i j:Bool)(q:K):=
  one_edge i q @ (one_edge j q)^.
Definition mark (k i j:Bool)(q:K):ap (e k) (leg i j q)=zigzag i j (ix k q):=
  CDNormalizerColumnSquare.CDNormalizerColumnSquare.pair_mark (e k) (rim_point k q) (one_edge i q) (one_edge j q)
    (one_mark k i q) (one_mark k j q).
Definition pole_mark (k i:Bool):
  ap (e k) (ap core (h(joinl i)))^ = (ap (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool) (h(joinl i)))^ :=
  ap_V (e k) _ @ ap inverse (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.left_mark Bool negb h Bool k i).
Definition original (q:K):=CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.read (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.drawing Bool negb h q) true false).
Definition evaluated (q:Q):=CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.read (global q) true false).
Definition outer (k:Bool)(q:K):=ltac:(
  let t:=eval cbv beta zeta delta [base CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.before] in (base k q) in
  lazymatch t with @CDNormalizerOuterColumns.CDNormalizerOuterColumns.moved ?a ?t ?v ?f ?x0 ?x1 ?y ?z ?l ?p ?r ?y' ?z' ?ey ?ez ?l' ?p' ?r' ?m ?j ?kk ?d=>
    exact (@mapped_back a t v f x0 x1 y z l p r y' z' ey ez l' p' r' m j kk d true false) end).
Let both (q0 q1:Q):=CDNormalizerOuterColumns.CDNormalizerOuterColumns.column (fun a=>ap (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool) (h(joinl a)))
  (fun a=>jglue (negb a) q0) (fun a=>jglue a q1).
Local Definition carried {q0 q1 q:Q}(w:q0=q1)(d:both q0 q):
  sq_GGGG 1 1 1 (ap (zigzag false true) w) (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.read d true false))=
  CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.read (transport (fun t=>both t q) w d) true false).
Proof. destruct w. reflexivity. Defined.
Definition reads (k:Bool)(q:K):=
  (ap (sq_GGGG 1 1 1 (ap (zigzag false true) (cross k q))) (outer k q)
    @ carried (cross k q) (base k q)) @ ap (fun c:CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.real Bool negb h Bool (ix k q)=>CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.read c true false))
      (globe k q)^.
End Geometry.
End CDNormalizerCarrierRead.

