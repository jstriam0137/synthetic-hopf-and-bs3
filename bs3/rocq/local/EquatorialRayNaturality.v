From HoTT Require Import Basics Types HSet.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Module EquatorialRayNaturality.
Section Rays.
Context {N V L X C S:Type}(hv:IsHSet V)(vertex:N->V)(draw:V->X)
 (angle:N->C)(cap:X->Join S C)(beta:forall z,cap(draw(vertex z))=joinr(angle z))
 (j:Join Bool L<~>C)(v:V)(b:Bool).
Let read:=functor_join (idmap:S->S) j^-1.
Definition ray (z:N)(at_vertex:vertex z=v)(arc:angle z=j(joinl b)):
 read(cap(draw v))=joinr(joinl b):=
 ap (read o cap) (ap draw at_vertex)^ @
 (ap read (beta z) @ ap joinr (ap j^-1 arc @ eissect j (joinl b))).
Definition reindex {m n:N}(q:m = n)(u:vertex m=v)(w:vertex n=v)
 (s:angle m=j(joinl b))(t:angle n=j(joinl b))(change:s=ap angle q @ t):
 ray m u s=ray n w t.
Proof.
 destruct q. cbn [ap] in change. destruct (path_ishprop u w).
 exact (ap (ray m u) (change @ concat_1p t)).
Defined.
End Rays.
End EquatorialRayNaturality.
