Require CDEulerHopfInput CDNormalizerCarrierColumns CDNormalizerCarrierLongitude CDNormalizerColumnLongitude CDNormalizerConeCoordinates CDNormalizerProjectiveSweep.
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres Spaces.Circle.
Require CDNormalizerCarrierRead CDNormalizerCarrierAngles.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCarrierMarkings.
Import CDNormalizerCarrierRead.CDNormalizerCarrierRead.
Local Notation pair:=CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path.
Local Definition compose_label {T U V:Type}(c:T->U)(f:U->V){x y z:T}
  (l:x=y)(p:x=z)(q:y=z)(j:l=p@q^)
  {p0:c x=c z}{q0:c y=c z}(a:p0=ap c p)(b:q0=ap c q)
  {p1:f(c x)=f(c z)}{q1:f(c y)=f(c z)}
  (d:ap (f o c) p=p1)(e:ap (f o c) q=q1):
  ap (ap f) ((ap (ap c) j @ pair c p q) @ ap011 (fun u v=>u@v^) a^ b^) @
    (pair f p0 q0 @ ap011 (fun u v=>u@v^)
      ((ap (ap f) a @ (ap_compose c f p)^) @ d) ((ap (ap f) b @ (ap_compose c f q)^) @ e))=
  (ap_compose c f l)^ @ ((ap (ap (f o c)) j @ pair (f o c) p q) @ ap011 (fun u v=>u@v^) d e).
Proof.
  revert p0 a. refine (paths_ind_r _ _ _). revert q0 b. refine (paths_ind_r _ _ _).
  destruct d,e. revert l j. refine (paths_ind_r _ _ _). destruct p,q. reflexivity.
Defined.
Local Definition push_inverse {T V:Type}(f:T->V){x y:T}
  {l r:x=y}{l' r':f x=f y}(a:l=r)(b:ap f l=l')(c:ap f r=r')(d:l'=r')
  (i:ap (ap f) a @ c=b@d):
  ap (ap f) (ap inverse a) @ (ap_V f r @ ap inverse c)=
  (ap_V f l @ ap inverse b) @ ap inverse d.
Proof. destruct a,b,d. cbn in i. assert (w:c=1) by exact ((concat_1p c)^ @ i). rewrite w. hott_simpl. Defined.
Local Definition back {T V:Type}(f:T->V){x y:T}{x' y':V}(a:x=y)
  (j:f x=x')(k:f y=y')(s:x'=y')(d:ap f a @ k=j@s):ap f a^ @ j=k@s^.
Proof. destruct a,j,s. cbn in d. rewrite ((concat_1p k)^ @ d). reflexivity. Defined.
Local Definition paste {T V:Type}(f:T->V){x y z:T}{x' y' z':V}{a:x=y}{b:y=z}
  {i:f x=x'}{j:f y=y'}{k:f z=z'}{l:x'=y'}{m:y'=z'}(v:ap f a@j=i@l)(w:ap f b@k=j@m):
  ap f (a@b) @ k=i @ (l@m).
Proof. destruct a,b,i,l,m. cbn in v,w. assert (j0:j=1) by exact ((concat_1p j)^ @ v).
  rewrite j0 in w. exact w.
Defined.
Section Marks.
Context `{Funext}(h:functor_join negb negb==idmap)
  (hh:forall i,h(joinl i)=zigzag (negb i) i i).
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation K:=(Join@{Set Set Set} Bool Unit).
Local Notation T:=(Susp@{Set} Unit).
Let core:=(@joinl Q Unit).
Let e:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.read_map Bool Bool.
Let m:=functor_join negb (idmap:Unit->Unit).
Let n:=functor_join negb (idmap:Bool->Bool).
Let ix (k:Bool):K->Q:=functor_join idmap (fun _:Unit=>k).
Local Notation mark:=CDNormalizerCarrierRead.CDNormalizerCarrierRead.mark.
Definition equator_mark (k i j b:Bool):
  mark k i j (joinl b)=pair (e k) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool i (joinl b)) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool j (joinl b)) @
    ap011 (fun u v=>u@v^) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.expected Bool Bool k i b) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.expected Bool Bool k j b).
Proof.
  exact (ap (fun d=>pair (e k) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool i (joinl b)) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool j (joinl b)) @ d)
    (ap011 (fun u v=>ap011 (fun p q=>p@q^) u v) (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.boundary Bool Bool k i b) (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.boundary Bool Bool k j b))).
Defined.
Definition via (i:Bool):ap core (h(joinl i))=leg (negb i) i (joinl i):=
  (ap (ap core) (hh i) @ pair core (jglue (negb i) i) (jglue i i)) @
    ap011 (fun u v=>u@v^) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool (negb i) i)^ (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool i i)^.
Definition carries_via (k i:Bool):
  ap (ap (e k)) (via i) @ mark k (negb i) i (joinl i)=
    CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.left_mark Bool negb h Bool k i @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.via h hh i.
Proof.
  refine (whiskerL _ (equator_mark k (negb i) i i) @ _).
  exact (compose_label core (e k) (h(joinl i)) (jglue (negb i) i) (jglue i i) (hh i)
    (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool (negb i) i) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_beta Bool i i)
    (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool (negb i) i) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool i i)).
Defined.
Definition carries_inverse (k i:Bool):
  ap (ap (e k)) (ap inverse (via i)) @ (ap_V (e k) (leg (negb i) i (joinl i)) @
     ap inverse (mark k (negb i) i (joinl i)))=pole_mark h k i @ ap inverse (CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.via h hh i):=
  push_inverse (e k) (via i) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.left_mark Bool negb h Bool k i) _ _ (carries_via k i).
Definition local_swap (q:K):leg false true q=(leg true false q)^:=
  CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool true q) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool false q).
Local Opaque CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.G.compare CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.rim CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair.
Definition carries_swap (k:Bool)(q:K):
  ap (ap (e k)) (local_swap q) @
    (ap_V (e k) (leg true false q) @ ap inverse (mark k true false q))=
      mark k false true q @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.swapped (ix k q).
Proof.
  lazymatch goal with |- _ @ (_ @ ap inverse ?am) = _=>
  let t:=eval cbv beta zeta delta [mark] in am in
  lazymatch t with @CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.S.pair_mark ?T ?V ?f ?x ?y ?z ?z' ?g ?p ?r ?p' ?r' ?a ?b=>
    exact (@CDNormalizerCarrierAngles.CDNormalizerCarrierAngles.exchange T V f x y z z' g p r p' r' a b) end end.
Defined.
Definition local_north:(ap core (h(joinl true)))^=leg true false (joinl true):=
  ap inverse (via true) @ (CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool false (joinl true)) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool true (joinl true)))^.
Definition local_south:(ap core (h(joinl false)))^=(leg true false (joinl false))^:=
  ap inverse (via false).
Definition carries_north (k:Bool):ap (ap (e k)) local_north @ mark k true false (joinl true)=
  pole_mark h k true @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.north h hh.
Proof.
  apply (paste (ap (e k)) (carries_inverse k true)).
  apply back. exact (CDNormalizerCarrierAngles.CDNormalizerCarrierAngles.exchange (e k) (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.G.compare Bool Bool Bool Unit (fun _:Unit=>k) (joinr (joinl true)))
    (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool false (joinl true)) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool true (joinl true))
    (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.rim Bool Bool k false (joinl true)) (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.rim Bool Bool k true (joinl true))).
Defined.
Definition carries_south (k:Bool):ap (ap (e k)) local_south @
  (ap_V (e k) (leg true false (joinl false)) @ ap inverse (mark k true false (joinl false)))=
   pole_mark h k false @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.south h hh:=carries_inverse k false.
Definition local_last (i:T):leg false true (m(susp_to_join Unit i))=
  (leg true false (susp_to_join Unit (susp_neg Unit i)))^:=
  local_swap (m(susp_to_join Unit i)) @ ap (fun q=>(leg true false q)^) (CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.unit_reflection i).
Context `{Univalence}.
Definition carries_last (k:Sphere@{Set} 0)(i:T):
  ap (ap (e (S0_to_Bool k))) (local_last i) @
    (ap_V (e (S0_to_Bool k)) (leg true false (susp_to_join Unit (susp_neg Unit i))) @
      ap inverse (mark (S0_to_Bool k) true false (susp_to_join Unit (susp_neg Unit i))))=
  (mark (S0_to_Bool k) false true (m(susp_to_join Unit i)) @ ap (zigzag false true)
    ((functor_join_compose negb (idmap:Unit->Unit) idmap (fun _:Unit=>S0_to_Bool k) _)^ @
      functor_join_compose idmap (fun _:Unit=>S0_to_Bool k) negb idmap _)) @ CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.swapped (n (ix (S0_to_Bool k) (susp_to_join Unit i))) @
      ap (fun t=>(CDEulerHopfInput.CDEulerHopfInput.arc t)^) (CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.mirror_index k i).
Proof.
  refine (CDNormalizerCarrierAngles.CDNormalizerCarrierAngles.moving (ix (S0_to_Bool k)) (e (S0_to_Bool k)) _ _ _ _ local_swap CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.swapped
    _ _ (carries_swap (S0_to_Bool k)) (CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.unit_reflection i) @ _).
  apply (@CDNormalizerCarrierAngles.CDNormalizerCarrierAngles.cross Q
    (@joinl Bool Q false=joinl true) (zigzag false true) (fun t=>(CDEulerHopfInput.CDEulerHopfInput.arc t)^) CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.swapped
    (ix (S0_to_Bool k) (m (susp_to_join Unit i))) (n (ix (S0_to_Bool k) (susp_to_join Unit i)))
    (ix (S0_to_Bool k) (susp_to_join Unit (susp_neg Unit i))) _ (mark (S0_to_Bool k) false true (m (susp_to_join Unit i))) _ _ _).
  revert i. snapply Susp_ind; [exact 1|exact 1|].
  intros []. assert (small:IsTrunc 1 Q) by exact (istrunc_equiv_istrunc _ PlaneCofiber.to_square).
  apply path_ishprop.
Defined.
End Marks.
End CDNormalizerCarrierMarkings.



