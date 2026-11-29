From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
From HoTT.Universes Require Import BAut.
Require Import SignedFlags SignedAntipode ChartMonodromy.
Require CapAnchorMonodromy.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module PolarCapAnchor.
Module N:=CapAnchorMonodromy.CapAnchorMonodromy.
Section Monodromy.
Context `{Univalence}{D I:Type}(U:D->I->BAut Bool)(S:D->BAut Bool)
 (E:D->Type).
Let labels:=fun d i=>(U d i).1.
Let X:=fun d=>signed_axis_sphere I (labels d).
Context (f:forall d,X d->Join (S d) (E d))(d:D)(q:d=d)
 (uq:forall i, ap (fun x=>U x i) q=switch_path(U d i))
 (sq:ap S q=switch_path(S d))(h:forall i,merely(labels d i<~>Bool)).
Let anti:=signed_axis_antipode I (labels d) h.
Let mon:=@polar_projection_commutes _ D I U S E f d q uq sq h.
Definition to_transport (x:X d):anti x=transport X q x:=
 ltac:(let t:=eval cbv beta zeta delta [mon polar_projection_commutes] in (mon x) in
 lazymatch t with (ap _ ?p @ _) @ _ =>exact p end).
Context (Z:D->Type)(v:forall t,Z t->X t)(a:forall t,Z t->E t)
 (beta:forall t z, f t (v t z)=joinr (a t z)).
Definition moved (z:Z d): anti(v d z)=v d (transport Z q z):=
 to_transport (v d z) @ N.moving v q z.
Definition angular (z:Z d):transport E q (a d z)=a d (transport Z q z):=N.moving a q z.
Definition commutes (z:Z d):
 ap (f d) (moved z) @ beta d (transport Z q z) =
 mon (v d z) @ ap (functor_join (signs_swap (S d)) (transport E q)) (beta d z) @
 ap joinr (angular z).
Proof.
 unfold moved,angular,mon,polar_projection_commutes.
 apply (N.adjusted X (fun d=>(S d).1) E Z f v a beta).
Defined.
End Monodromy.
End PolarCapAnchor.
