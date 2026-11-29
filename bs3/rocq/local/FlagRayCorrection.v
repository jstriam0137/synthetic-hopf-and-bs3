From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Require SwappedRayGauge.
Local Open Scope path_scope.
Module FlagRayCorrection.
Section Rays.
Context {V C L X:Type}(j:Join Bool L<~>C)(cap:X->Join V C).
Let read:=functor_join (idmap:V->V) j^-1.
Context {x:X}{c:C}(pn:cap x=joinr c)(b:Bool).
Definition at_mark {v:C}(hn:c=v)(s:v=j(joinl b)):
 ap read (pn @ ap joinr hn) @ ap joinr (ap j^-1 s @ eissect j (joinl b)) =
 ap read pn @ ap joinr (ap j^-1 (hn @ s) @ eissect j (joinl b)).
Proof.
 rewrite ap_pp, SwappedRayGauge.SwappedRayGauge.ap_on_joinr. rewrite concat_pp_p.
apply ap. rewrite <- (ap_pp joinr), (ap_pp j^-1 hn s), concat_pp_p. reflexivity.
Defined.
Definition north (hn:c=j(joinl true)):
 ap read (pn @ ap joinr hn) @ ap joinr (eissect j (joinl true)) =
 ap read pn @ ap joinr (ap j^-1 hn @ eissect j (joinl true)).
Proof.
 rewrite ap_pp, SwappedRayGauge.SwappedRayGauge.ap_on_joinr,concat_pp_p. apply ap.
 exact (ap_pp (@joinr V (Join Bool L)) (ap j^-1 hn) (eissect j (joinl true)))^.
Defined.
Definition reindexed {x0:X}(e:x=x0){u:Join V (Join Bool L)}(endp:read(joinr c)=u):
 ap read (ap cap e^ @ pn) @ endp = ap (read o cap) e^ @ (ap read pn @ endp).
Proof. destruct e. cbn [ap inverse]. rewrite !concat_1p. reflexivity. Defined.
End Rays.
End FlagRayCorrection.
