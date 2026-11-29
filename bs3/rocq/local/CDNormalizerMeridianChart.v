Require CDProjectiveRotations.
From HoTT Require Import Basics Types Colimits.Pushout Homotopy.Join Homotopy.Suspension.
From HoTT Require Import Homotopy.HSpaceS1 Spaces.Spheres.
Require Import ProjectivePlane.
Require CDNormalizerWeightedEuler CDRelativeSquareMap CDEulerCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerMeridianChart.
Section Classifier.
Context `{Funext} {Q T:Type}.
Local Notation X:=(Join Bool Q).
Let v:=(joinl true:X). Let w:=(joinl false:X).
Let arc (q:Q):v=w:=zigzag true false q.
Let obs:={ns:T*T & Q->fst ns=snd ns}.
Let read (f:X->T):obs:=((f v,f w);fun q=>ap f (arc q)).
Let equiv_read:IsEquiv read.
Proof.
  pose (e:=(equiv_Susp_rec Q T) oE (equiv_precompose' (equiv_join_susp Q)^-1 (C:=T))).
  refine (isequiv_homotopic' e _). intro f. apply (path_sigma' _ 1),path_forall. intro q.
  refine (ap_compose (susp_to_join Q) f (merid q) @ _).
  apply (ap (ap f)). unfold susp_to_join. apply Susp_rec_beta_merid.
Defined.
Definition charts (z:obs):=
  { f:CDRelativeSquareMap.CDRelativeSquareMap.sections (fun _:X=>T) v w (fst z.1) (snd z.1)
    & forall q:Q,CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.mark f.1 (fst f.2) (snd f.2) (arc q) (z.2 q) }.
Let native (f:X->T):charts (read f):=((f;(1,1));fun _=>1).
Let inward (z:obs)(a:hfiber read z):charts z:=transport charts a.2 (native a.1).
Let beta (f:X->T)(s:Q->f v=f w)(p:(read f).2=s):
  inward ((read f).1;s) (f;path_sigma' _ 1 p) =
  ((f;(1,1));apD10 p) :> charts ((read f).1;s).
Proof. destruct p. reflexivity. Defined.
Let hit (z:obs)(a:charts z): {b:hfiber read z & inward z b=a}.
Proof.
  destruct z as [[n s] l], a as [[f [en es]] k]. cbn [fst snd pr1 pr2] in *.
  destruct en,es.
  pose (p:=path_forall (fun q=>ap f (arc q)) l k).
  exists (f;@path_sigma' (T*T) (fun ns=>Q->fst ns=snd ns) (f v,f w) (f v,f w) _ _ 1 p).
  refine (beta f l p @ _).
  apply (ap (fun t=>((f;(1,1));t):charts ((f v,f w);l))).
  apply path_forall. intro q. exact (apD10_path_forall (fun q=>ap f (arc q)) l k q).
Defined.
Definition unique (z:obs)(a b:charts z):a=b :=
  (hit z a).2^ @ ap (inward z)
    (@path_contr _ (contr_map_isequiv (Build_Equiv _ _ read equiv_read) z) (hit z a).1 (hit z b).1)
    @ (hit z b).2.
End Classifier.
Section Euler.
Context `{Univalence}.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation Y:=(Join@{Set Set Set} Bool Q).
Local Notation C:=(Sphere@{Set} 1).
Local Notation rpm:=two_point_origin@{Set Set Set _}.
Let project:Y->Susp@{Set} C:=functor_susp CDEulerCoordinates.CDEulerCoordinates.read o join_to_susp Q.
Let k (p:C):=sgop_s1 (HopfStage.complex_conj p).
Let rot (p:C):Q->Q:=CDProjectiveRotations.CDProjectiveRotations.rotate rpm p.
Let read_arc (q:Q):ap project (zigzag true false q)=merid (CDEulerCoordinates.CDEulerCoordinates.read q).
Proof. unfold zigzag. rewrite ap_pp,ap_V,!CDEulerCoordinates.CDEulerCoordinates.read2_edge. apply concat_p1. Defined.
Let turn_arc (p:C)(q:Q):ap (functor_join idmap (rot p)) (zigzag true false q)=zigzag true false (rot p q).
Proof. unfold zigzag. rewrite ap_pp,ap_V,!functor_join_beta_jglue. reflexivity. Defined.
Definition explicit (p:C):CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.markings (CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.axial p) p:= fun q=>
  ap_compose (functor_join idmap (rot p)) project (zigzag true false q) @
    ap (ap project) (turn_arc p q) @ read_arc (rot p q) @ ap merid (CDEulerCoordinates.CDEulerCoordinates.rotation_coordinate p q).
Definition weighted_reading (p:C):CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.geometry (CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.axial p) p (explicit p).
Proof.
  pose (c:=CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.meridian_chart p).
  pose (z:=((North,South); fun q:Q=>merid (k p (CDEulerCoordinates.CDEulerCoordinates.read q))) :
    {ns:(Susp C)*(Susp C) & Q->fst ns=snd ns}).
  refine (transport (fun h:charts z=>CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.geometry h.1 p h.2)
    (unique z (CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.axial p;c.1) (CDNormalizerWeightedEuler.CDNormalizerWeightedEuler.axial p;explicit p)) _).
  exact c.2.
Defined.
End Euler.
End CDNormalizerMeridianChart.
