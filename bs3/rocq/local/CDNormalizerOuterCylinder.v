(** The longitude of a homotopy built by outer join induction, computed
    from the two selected edge squares.  This applies before reading
    the angular coordinates in the sphere. *)
From HoTT Require Import Basics Types Cubical.PathSquare Homotopy.Join Homotopy.Suspension Spaces.Spheres.
Require CDJoinNaturalityBeta.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDNormalizerOuterCylinder.
Module N:=CDJoinNaturalityBeta.CDJoinNaturalityBeta.
Section Splice.
Context {X Y:Type}(f g:X->Y).
Definition zig {x y z:X}(p:x=y)(q:z=y)(l:f x=g x)(m:f y=g y)(r:f z=g z)
  (a:ap f p @ m=l @ ap g p)(b:ap f q @ m=r @ ap g q):
  ap f (p @ q^) @ r=l @ ap g (p @ q^).
Proof.
  destruct p,q.
  exact (concat_1p r @ (concat_p1 r)^ @ b^ @ a).
Defined.
Definition zig_actual (h:f==g){x y z:X}(p:x=y)(q:z=y):
  concat_Ap h (p @ q^)=zig p q (h x) (h y) (h z) (concat_Ap h p) (concat_Ap h q).
Proof.
  destruct p,q. cbn [zig concat_Ap ap inverse concat].
  lazymatch goal with |- context[h ?a]=>generalize (h a);generalize (g a) end.
  intros u v. destruct v. reflexivity.
Defined.
End Splice.
Section Outer.
Context {A B Y:Type}(f g:Join A B->Y)
  (l:forall a,f(joinl a)=g(joinl a))(r:forall b,f(joinr b)=g(joinr b))
  (c:forall a b,ap f (jglue a b) @ r b=l a @ ap g (jglue a b)).
Definition sweep:=Join_ind_FlFr f g l r c.
Definition rectangle (i j:A)(q:B):=
  zig f g (jglue i q) (jglue j q) (l i) (r q) (l j) (c i q) (c j q).
Definition rectangle_beta (i j:A)(q:B):
  concat_Ap sweep (zigzag i j q)=rectangle i j q.
Proof.
  refine (zig_actual f g sweep (jglue i q) (jglue j q) @ _).
  exact (ap011 (zig f g (jglue i q) (jglue j q) (l i) (r q) (l j))
    (N.edge f g l r c i q) (N.edge f g l r c j q)).
Defined.
End Outer.
Section Longitude.
Context {B:Type}(v:B->B).
Let F:=functor_join negb v.
Let arc (q:B):@joinl Bool B true=joinl false:=zigzag true false q.
Let arc_flip (q:B):ap F (arc q)=(arc (v q))^.
Proof. unfold arc,zigzag,F. rewrite ap_pp,ap_V,!functor_join_beta_jglue,inv_pp,inv_V. reflexivity. Defined.
Context (b0 b1:B).
Let left (i:Bool):@joinl Bool B i=F (joinl i):=
  if i as j return @joinl Bool B j=F (joinl j) then arc b0 else (arc b1)^.
Context (r:forall q:B,joinr q=F(joinr q))
  (c:forall i q,ap idmap (jglue i q) @ r q=left i @ ap F (jglue i q)).
Let h:=sweep idmap F left r c.
Let convert (q:B)
  (s:ap idmap (arc q) @ left false=left true @ ap F (arc q)):
  PathSquare (arc b0) (arc b1)^ (arc q) (arc (v q))^:=
  sq_path ((1 @@ (arc_flip q)^) @ s^ @ (ap_idmap (arc q) @@ 1)).
Definition native (q:B):=convert q (concat_Ap h (arc q)).
Definition recipe (q:B):=convert q (rectangle idmap F left r c true false q).
Definition computes (q:B):native q=recipe q:=
  ap (convert q) (rectangle_beta idmap F left r c true false q).
End Longitude.
End CDNormalizerOuterCylinder.
