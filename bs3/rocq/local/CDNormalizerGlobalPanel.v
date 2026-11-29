From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Suspension Spaces.Spheres.
From Octonionic Require Import BRDiamondNaturality.
Require CDCanonicalPanel CDRelativeSquareMap CDNormalizerDiskPanel CDBRLongitudeHemisphere.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Module CDNormalizerGlobalPanel.

Local Definition lift_read {X Y:Type}(h:X->Y)(P:Y->Type)(f:forall y,P y)
  (x y:X)(p:x=y)(q:h x=h y)(e:ap h p=q):
  transport2 P e^ (f (h x)) @ ((transport_compose P h p (f (h x)))^ @
  (ap (transport (fun t=>P (h t)) p) 1^ @ apD (fun t=>f (h t)) p @ 1))=apD f q.
Proof. destruct e,p. reflexivity. Defined.

Definition close_restrict `{Funext} {A:Type@{Set}} (P:Susp A->Type) {n:P North}{s:P South}
  (v:CDCanonicalPanel.CDCanonicalPanel.relative P n s):v=CDCanonicalPanel.CDCanonicalPanel.close P (CDCanonicalPanel.CDCanonicalPanel.restrict P v).
Proof.
  destruct v as [v [en es]]. destruct en,es.
  pose (eta:=Susp_ind_eta_homotopic v).
  refine (@CDRelativeSquareMap.CDRelativeSquareMap.fixed_path _ (Susp A) P North South (v North) (v South)
    (v;(1,1)) (Susp_ind P (v North) (v South) (fun k=>apD v (merid k));(1,1))
    eta 1 1 @ _).
  refine (ap (fun p=>((Susp_ind P (v North) (v South) p;(1,1)):
    CDCanonicalPanel.CDCanonicalPanel.relative P (v North) (v South))) _).
  apply path_forall. intro k. symmetry.
  exact (lift_read (chamber_inclusion k) P v North South (merid tt) (merid k)
    (functor_susp_beta_merid (fun _:Unit=>k) tt)).
Defined.
Section Uniform.
Context `{Univalence}.
Local Notation A:=(Sphere@{Set} 0).
Definition actual:@CDCanonicalPanel.CDCanonicalPanel.relative (Susp A) (@CDCanonicalPanel.CDCanonicalPanel.square A) North South CDCanonicalPanel.CDCanonicalPanel.north CDCanonicalPanel.CDCanonicalPanel.south:=
  (CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked;(CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked_north,CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked_south)).
Definition relative_canonical:actual=CDCanonicalPanel.CDCanonicalPanel.canonical A.
Proof.
  refine (close_restrict CDCanonicalPanel.CDCanonicalPanel.square actual @ _).
  apply (ap (CDCanonicalPanel.CDCanonicalPanel.close CDCanonicalPanel.CDCanonicalPanel.square)),path_forall. intro k.
  pose (d:=CDNormalizerDiskPanel.CDNormalizerDiskPanel.marked_disk k).
  exact (d.2 @ ap (CDCanonicalPanel.CDCanonicalPanel.send_panel k) (path_contr d.1 (center CDCanonicalPanel.CDCanonicalPanel.disk))).
Defined.
Definition uniform (x:Susp A):CDBRLongitudeHemisphere.CDBRLongitudeHemisphere.marked x=(CDCanonicalPanel.CDCanonicalPanel.canonical A).1 x:=
  ap (fun t:@CDCanonicalPanel.CDCanonicalPanel.relative (Susp A) (@CDCanonicalPanel.CDCanonicalPanel.square A) North South CDCanonicalPanel.CDCanonicalPanel.north CDCanonicalPanel.CDCanonicalPanel.south=>t.1 x)
    relative_canonical.
End Uniform.
End CDNormalizerGlobalPanel.
