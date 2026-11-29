From HoTT Require Import Basics Types Pointed Truncations.
From HoTT.Homotopy Require Import Join.
Require Import UniversalAxis.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module SwitchedChartAnchor.
Section Switch.
Context {X Y:Type}(r:X->X)(b s:Y->Y)(com:s o b==b o s)(f:X->Y)(c:f o r == b o f)
 (x y:X)(src:r x = y)(n m:Y)(link:b n = m)(pn:f x = n)(pm:f y = m)
 (input:ap f src @ pm = c x @ ap b pn @ link)
 (ns:s n = n)(ms:s m = m)(action:ap s link @ ms = com n @ ap b ns @ link).
Definition square:ap (s o f) src @ (ap s pm @ ms)=
 (ap s (c x) @ com (f x)) @ ap b (ap s pn @ ns) @ link.
Proof.
 rewrite (ap_compose f s), concat_p_pp, <- ap_pp, input, !ap_pp.
 pose proof (concat_Ap com pn) as nat. rewrite (ap_compose b s),(ap_compose s b) in nat.
 rewrite !concat_pp_p. rewrite action, !concat_pp_p.
 apply (ap (concat (ap s (c x)))).
 rewrite (concat_p_pp (ap s (ap b pn)) (com n)), nat.
 rewrite !concat_pp_p. reflexivity.
Defined.
End Switch.

Section Polar.
Context `{Univalence}(T:polar_base)(n m:polar_circle T)(link:polar_halfturn T.1 @ n=m).
Let sw:=functor_join (polar_swap T.1) (idmap:polar_circle T->polar_circle T).
Definition at_equator: ap sw (ap joinr link) @ 1 =
 (idpath(joinr (polar_halfturn T.1@n)) @ ap (polar_antipode T) (idpath(joinr n))) @ ap joinr link.
Proof.
 rewrite concat_p1, concat_1p. refine ((ap_compose joinr sw link)^ @ _). reflexivity.
Defined.
End Polar.
End SwitchedChartAnchor.
