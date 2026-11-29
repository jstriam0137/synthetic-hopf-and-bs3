From HoTT Require Import Basics Types Pointed Homotopy.Join Homotopy.Join.TriJoin.
Require CDTransverseExtension CDTransverseEndpoints CDJoinedCorrection.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module CDTransverseSignedSweep.
Module X:=CDTransverseExtension.CDTransverseExtension.
Module E:=CDTransverseEndpoints.CDTransverseEndpoints.
Module J:=CDJoinedCorrection.CDJoinedCorrection.
Section Sweep.
Context (A B C:Type)(f:A->A)(g:B->B).
Let Q:=Join A B.
Let Y:=TriJoin A B C.
Let u:=functor_join f g.
Let F:=functor_join f (functor_join g (idmap:C->C)).
Let plane:=X.plane A B C.
Definition halfturn (p:u=idmap)(y:Y):F y=y:=
 (E.endpoint A B C f g y)^ @ (X.sweep A B C p y @ E.unit_endpoint A B C y).
Definition on_axis (p:u=idmap)(k:C):halfturn p (join3 k)=1 :=
  whiskerL 1 (whiskerR (X.fixes_axis A B C p k) 1).
Let incoming (z:Q):F (plane z)=plane (u z):=
  (E.endpoint A B C f g (plane z))^ @ X.equator A B C u z.
Let outgoing (z:Q):plane z=plane z:=
  (X.equator A B C idmap z)^ @ E.unit_endpoint A B C (plane z).
Local Definition move {T:Type}{a b c d e f':T}{p:a=b}{q:b=c}{r:c=d}
  {u0:b=e}{v:e=f'}{s:c=f'}(eq:q@s=u0@v):
 p@(q@r)=(p@u0)@(v@(s^@r)).
Proof. destruct p,q,r,u0,s. cbn in eq. rewrite concat_1p in eq. destruct eq. reflexivity. Defined.
Definition equatorial (p:u=idmap)(z:Q):
 halfturn p (plane z)=incoming z @ (ap plane (ap10 p z) @ outgoing z) :=
 move (X.equator_sweep A B C p z).
Definition first (p:u=idmap)(a:A):
 halfturn p (join1 a)=ap plane (ap10 p (joinl a)) :=
 equatorial p (joinl a) @ concat_1p _ @ concat_p1 _.
Definition second (p:u=idmap)(b:B):
 halfturn p (join2 b)=ap plane (ap10 p (joinr b)) :=
 equatorial p (joinr b) @ concat_1p _ @ concat_p1 _.
End Sweep.
End CDTransverseSignedSweep.
