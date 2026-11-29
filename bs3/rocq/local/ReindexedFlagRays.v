From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require FlagRayCorrection.
Local Open Scope path_scope.
Module ReindexedFlagRays.
Module F:=FlagRayCorrection.FlagRayCorrection.
Section Rays.
Context {V C L X:Type}(j:Join Bool L<~>C)(cap:X->Join V C).
Let read:=functor_join (idmap:V->V) j^-1.
Context {x y:X}(e:x=y){c:C}(pn:cap x=joinr c).
Definition north (u:c=j(joinl true)):
 ap read ((ap cap e^ @ pn) @ ap joinr u) @ ap joinr (eissect j (joinl true))=
 ap (read o cap) e^ @ (ap read pn @ ap joinr (ap j^-1 u @ eissect j (joinl true))).
Proof.
 destruct e. cbn [ap inverse]. rewrite !concat_1p. exact (F.north j cap pn u).
Defined.
Definition south {v:C}(u:c=v)(s:v=j(joinl false)):
 ap read ((ap cap e^ @ pn) @ ap joinr u) @ ap joinr (ap j^-1 s @ eissect j (joinl false))=
 ap (read o cap) e^ @ (ap read pn @ ap joinr (ap j^-1 (u @ s) @ eissect j (joinl false))).
Proof.
 destruct e. cbn [ap inverse]. rewrite !concat_1p. exact (F.at_mark j cap pn false u s).
Defined.
End Rays.
End ReindexedFlagRays.
