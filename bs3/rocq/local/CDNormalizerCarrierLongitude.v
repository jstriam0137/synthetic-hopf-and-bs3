Require CDEulerHopfInput CDNormalizerCarrierColumns.
(** The four explicit edges on the signed carrier longitude. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Join.TriJoin Homotopy.Suspension Spaces.Spheres.
Require CDNormalizerProjectiveSweep CDNormalizerColumnLongitude CDNormalizerConeCoordinates.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerCarrierLongitude.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Local Notation K:=(Join@{Set Set Set} Bool Unit).
Local Notation L:=(Join@{Set Set Set} Q Unit).
Local Notation T:=(Susp@{Set} Unit).
Local Notation n:=(functor_join negb (idmap:Bool->Bool)).
Local Notation m:=(functor_join negb (idmap:Unit->Unit)).
Definition reverse_pair {V:Type}{x y z:V}(p:x=z)(q:y=z):q@p^=(p@q^)^.
Proof. destruct p,q. reflexivity. Defined.
Section Signed.
Context `{Funext}(h:functor_join negb negb==idmap)
  (hh:forall i,h(joinl i)=zigzag (negb i) i i).
Let plane:=CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.P.plane Bool Bool Bool.
Let core:=(@joinl Q Unit).
Definition via (i:Bool):ap plane (h(joinl i))=zigzag (negb i) i (@joinl Bool Bool i):=
  ap (ap plane) (hh i) @ CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.J.pair_path plane _ _ @
    ap011 (fun p q=>p @ q^) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool (negb i) i) (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.plane_beta Bool Bool i i).
Definition north:(ap plane (h(joinl true)))^=CDEulerHopfInput.CDEulerHopfInput.arc (joinl true):=
  ap inverse (via true) @ (reverse_pair (jglue false (@joinl Bool Bool true)) (jglue true (joinl true)))^.
Definition south:(ap plane (h(joinl false)))^=(CDEulerHopfInput.CDEulerHopfInput.arc (joinl false))^:=ap inverse (via false).
Definition swapped (q:Q):zigzag false true q=(CDEulerHopfInput.CDEulerHopfInput.arc q)^:=reverse_pair (jglue true q) (jglue false q).
Definition raw:CDNormalizerConeCoordinates.CDNormalizerConeCoordinates.native_type.
Proof.
  intro q.
  exact (sq_GGGG north south 1 (swapped (n q))
    (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.S.read (CDNormalizerProjectiveSweep.CDNormalizerProjectiveSweep.columns Bool negb h Bool q) true false))).
Defined.
Let r (i:T):core(joinl true)=core(joinl false):=
  CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool true (susp_to_join Unit i) @ (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.local_edge Bool false (susp_to_join Unit i))^.
Local Instance closed:Contr L:=contr_equiv (Join Unit Q) (equiv_join_sym Unit Q).
Definition local (i:T):PathSquare (r North) (r South)^ (r i) (r (susp_neg Unit i))^.
Proof.
  apply (sq_GGGG (path_contr _ _) (path_contr _ _) 1 (path_contr _ _)
    (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.S.read (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.drawing Bool negb h (susp_to_join Unit i)) true false))).
Defined.
Definition panel:CDNormalizerConeReader.CDNormalizerConeReader.panels r:=
  (local;(path_contr _ _,path_contr _ _)).
End Signed.
End CDNormalizerCarrierLongitude.
