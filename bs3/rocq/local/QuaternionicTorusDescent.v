From HoTT Require Import Basics Types Pointed.
From HoTT.Homotopy Require Import HSpace.
From HoTT.Spaces Require Import Spheres.
Require HopfStage QuaternionicMultiplicationComparison SuspendedComplexHopf.
Local Open Scope path_scope.
Local Open Scope pointed_scope.

Module QuaternionicTorusDescent.
Module H := SuspendedComplexHopf.SuspendedComplexHopf.
Module C := QuaternionicMultiplicationComparison.QuaternionicMultiplicationComparison.

Local Definition cancel_endpoint {V:Type} {b z:V}
  (w:b=b) (p q:b=z) (r:z=b) :
  (w^ @ (p @ r)) @ (q @ r)^ = (w^ @ p) @ q^.
Proof. destruct r. rewrite !concat_p1. reflexivity. Defined.

Section Descent.
  Context `{Univalence} {B:pType} (e:psphere@{Set} 3 <~>* loops B).
  Local Notation S3 := (psphere@{Set} 3).
  Local Notation S2 := (psphere@{Set} 2).
  Local Notation m := (@hspace_op S3 HopfStage.sphere3_hspace).
  Context {K:Type} (origin:K) (t:K->B) (base:t origin=point B)
    (J:K->Type) (read:forall k,J k -> point B=t k)
    (coord:S3->J origin) (read_at:forall x,read origin (coord x) @ base = e x)
    (left_action:forall (a:S3) k,J k->J k)
    (action_at:forall a x,left_action a origin (coord x)=coord (m a x))
    (surface:sig J <~> S2)
    (projection_at:forall x,surface (origin;coord x)=H.eta x).

  (** Left multiplication acts within each right-circle torsor join. The
      two paths have a common endpoint, so their difference is a loop
      over the total space, which the chosen chart identifies with S². *)
  Definition on_total (a:S3) (v:sig J) : loops B :=
    ((e a)^ @ read v.1 (left_action a v.1 v.2)) @ (read v.1 v.2)^.

  Definition on_sphere (a:S3) (s:S2) : loops B := on_total a (surface^-1 s).

  Definition factor (a x:S3) : H.middle_difference e a x=on_sphere a (H.eta x).
  Proof.
    unfold on_sphere. rewrite <- (projection_at x), eissect.
    unfold H.middle_difference, on_total. cbn [proj1 proj2].
    rewrite (action_at a x), <- (read_at (m a x)), <- (read_at x).
    apply cancel_endpoint.
  Defined.

  Definition square (a x:S3) :
    C.difference e a x @ C.difference e a x=1 :=
    H.difference_square e on_sphere factor a x.

End Descent.
End QuaternionicTorusDescent.
