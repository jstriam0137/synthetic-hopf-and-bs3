Require CDNormalizerCarrierColumns CDNormalizerColumnLongitude CDNormalizerColumnSquare.
From HoTT Require Import Basics Types Pointed Cubical.PathSquare Homotopy.Join Spaces.Circle.
Require Import PlaneCofiber.
Require CDNormalizerCarrierLongitude.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDCarrierEquatorialCaps.
Local Notation Q:=(Join@{Set Set Set} Bool Bool).
Section Circle.
Context `{Univalence}(h:functor_join negb negb==idmap)(hh:forall i,h(joinl i)=zigzag (negb i) i i).
Let arc (k:Bool):@joinl Bool Bool true=joinl false:=zigzag true false k.
Definition north:(h(joinl true))^=arc true:=
 ap inverse (hh true) @ (CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair (jglue false true) (jglue true true))^.
Definition south:(h(joinl false))^=(arc false)^:=ap inverse (hh false).
Definition rim (k:Bool):zigzag false true k=(arc k)^:=CDNormalizerCarrierLongitude.CDNormalizerCarrierLongitude.reverse_pair (jglue true k) (jglue false k).
Definition read (b:Bool):PathSquare (arc true) (arc false)^ (arc b) (arc (negb b))^:=
 sq_GGGG north south 1 (rim (negb b)) (CDNormalizerColumnLongitude.CDNormalizerColumnLongitude.reverse (CDNormalizerColumnSquare.CDNormalizerColumnSquare.read (CDNormalizerCarrierColumns.CDNormalizerCarrierColumns.eq_column Bool negb h b) true false)).
Local Instance small:IsTrunc 1 Q:=istrunc_equiv_istrunc _ PlaneCofiber.to_square.
Definition at_north:read true=sq_path 1:=@path_ishprop _ (istrunc_equiv_istrunc _ sq_path) _ _.
Definition at_south:read false=sq_path (concat_pV _ @ (concat_pV _)^):=@path_ishprop _ (istrunc_equiv_istrunc _ sq_path) _ _.
End Circle.
End CDCarrierEquatorialCaps.
