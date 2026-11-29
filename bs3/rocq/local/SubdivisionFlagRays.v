From HoTT Require Import Basics Types HSet.
From HoTT.Homotopy Require Import Join.
Require EquatorialRayNaturality ReindexedFlagRays.
Local Open Scope path_scope.
Module SubdivisionFlagRays.
Module E:=EquatorialRayNaturality.EquatorialRayNaturality.
Module R:=ReindexedFlagRays.ReindexedFlagRays.
Section Vertices.
Context {N V L X C S:Type}(hv:IsHSet V)(vertex:N->V)(draw:V->X)
 (angle:N->C)(cap:X->Join S C)(beta:forall z,cap(draw(vertex z))=joinr(angle z))
 (j:Join Bool L<~>C)(physical:Bool->V).
Let read:=functor_join (idmap:S->S) j^-1.
Context (z z' minus:N)(eta:z' = minus)(en:vertex z=physical true)
 (es:vertex z'=physical false)(em:vertex minus=physical false)(a:C->C)
 (q:a(angle z)=angle z')(hn:angle z=j(joinl true))(s:a(j(joinl true))=j(joinl false))
 (hm:angle minus=j(joinl false)).
Let hs:=q^ @ ap a hn.
Context (gauge:hs @ s = ap angle eta @ hm).
Let pn:=ap cap (ap draw en)^ @ beta z.
Let ps:=ap cap (ap draw es)^ @ beta z'.
Definition north:
 ap read (pn @ ap joinr hn) @ ap joinr (eissect j (joinl true)) =
 E.ray vertex draw angle cap beta j (physical true) true z en hn:=
 R.north j cap (ap draw en) (beta z) hn.
Definition south:
 ap read (ps @ ap joinr hs) @ ap joinr (ap j^-1 s @ eissect j (joinl false)) =
 E.ray vertex draw angle cap beta j (physical false) false minus em hm:=
 R.south j cap (ap draw es) (beta z') hs s @
 E.reindex hv vertex draw angle cap beta j (physical false) false eta es em (hs @ s) hm gauge.
End Vertices.
End SubdivisionFlagRays.
