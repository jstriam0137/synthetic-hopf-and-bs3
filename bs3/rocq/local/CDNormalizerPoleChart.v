(** Read the normalized equatorial square in a map of the four-edge
    circle, retaining the chosen computation on each edge. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join.
From Octonionic Require Import BRDiamondNaturality.
Require CDCarrierEquatorialCaps CDCarrierDoubleRead CDNormalizerAngularRebase CDNormalizerCarrierMarkings.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerPoleChart.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation pair:=CDCarrierDoubleRead.CDCarrierDoubleRead.pair.
Local Notation vmark:=CDCarrierDoubleRead.CDCarrierDoubleRead.vmark.
Local Notation reverse_pair:=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair.
Local Notation source_north:=CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.north.
Local Notation source_south:=CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.south.
Local Notation source_rim:=CDCarrierEquatorialCaps.CDCarrierEquatorialCaps.rim.
Local Definition swap {X Y:Type}(f:X->Y){x y z:X}(p:x=z)(q:y=z)
  {r:f x=f z}{s:f y=f z}(a:ap f p=r)(b:ap f q=s):
  ap (ap f) (reverse_pair p q) @ vmark f (pair f a b)=
    pair f b a @ reverse_pair r s.
Proof. destruct a,b,p,q. reflexivity. Defined.
Section Chart.
Context (h:functor_join negb negb==idmap)
  (hh:forall i,h(joinl i)=zigzag (negb i) i i).
Context {V:Type@{Set}}(f:Q->V)
  (edge:forall a b:Bool,f(joinl a)=f(joinr b))
  (beta:forall a b,ap f (jglue a b)=edge a b).
Let arc (i j b:Bool):=edge i b @ (edge j b)^.
Definition axis (i j b:Bool):ap f (zigzag i j b)=arc i j b:=
  pair f (beta i b) (beta j b).
Definition via (i:Bool):ap f (h(joinl i))=arc (negb i) i i:=
  (ap (ap f) (hh i) @ CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path f
    (jglue (negb i) i) (jglue i i)) @
    ap011 (fun p q=>p@q^) (beta (negb i) i) (beta i i).
Let regroup (i:Bool):ap (ap f) (hh i) @ axis (negb i) i i=via i:=concat_p_pp _ _ _.
Definition poleN:=ap inverse (via true) @ (reverse_pair (edge false true) (edge true true))^.
Definition poleS:=ap inverse (via false).
Definition mirror (b:Bool):=reverse_pair (edge true b) (edge false b).
Let pre (i:Bool):=vmark f (idpath (ap f (h(joinl i)))).
Definition via_mark (i:Bool):
  ap (ap f) (hh i) @ axis (negb i) i i=1 @ via i:=
  regroup i @ (concat_1p _)^.
Definition inverse_mark (i:Bool):
  ap (ap f) (ap inverse (hh i)) @ vmark f (axis (negb i) i i)=pre i @ ap inverse (via i):=
  CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.push_inverse f (hh i) 1 _ _ (via_mark i).
Local Definition smark:ap (ap f) (source_south h hh) @ vmark f (axis true false false)=pre false @ poleS:=
  inverse_mark false.
Local Definition nmark:ap (ap f) (source_north h hh) @ axis true false true=pre true @ poleN.
Proof.
  apply (CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.paste (ap f) (inverse_mark true)).
  apply CDNormalizerCarrierMarkings.CDNormalizerCarrierMarkings.back. apply swap.
Defined.
Local Definition rmark (b:Bool):ap (ap f) (source_rim b) @ vmark f (axis true false b)=
  axis false true b @ mirror b:=swap f _ _ _ _.
Definition push (b:Bool)(z:PathSquare (h(joinl true))^ (h(joinl false))^
  (zigzag true false b) (zigzag false true (negb b))):=
  sq_GGGG (pre true) (pre false) (axis true false b) (axis false true (negb b)) (sq_ap f z).
Definition normalize (b:Bool) z:=
  sq_GGGG poleN poleS 1 (mirror (negb b)) (push b z).
Definition present (b:Bool)(z:PathSquare (h(joinl true))^ (h(joinl false))^
  (zigzag true false b) (zigzag false true (negb b))):
  map_oriented_square f (axis true false true) (axis true false false)
    (axis true false b) (axis true false (negb b))
    (sq_GGGG (source_north h hh) (source_south h hh) 1 (source_rim (negb b)) z)
  = normalize b z.
Proof.
  unfold map_oriented_square,normalize,push.
  refine (CDNormalizerAngularRebase.CDNormalizerAngularRebase.image f
    _ _ _ _ _ _ _ _ _ _ 1 _ 1 _ _ nmark smark _ z _ 1).
  rewrite !concat_p1. apply rmark.
Defined.
End Chart.
End CDNormalizerPoleChart.
