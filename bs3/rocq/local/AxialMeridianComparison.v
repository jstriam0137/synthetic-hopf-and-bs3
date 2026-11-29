From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require PolarMeridianCoherence TrijoinPolarMeridian MixedPolarMeridian.
Local Open Scope path_scope.
Module AxialMeridianComparison.
Local Notation inv_rule:=PolarMeridianCoherence.PolarMeridianCoherence.inverts.
Local Notation carry:=PolarMeridianCoherence.PolarMeridianCoherence.carry.
Local Notation reverse_tri:=PolarMeridianCoherence.PolarMeridianCoherence.reverse_triangle.
Local Definition reverse_join {N Q:Type}(n:N){q u:Q}(p:q=u):
 reverse_tri (jglue n q) (ap (@joinr N Q) p) (triangle_v n p) (ap_V joinr p)^=triangle_v n p^.
Proof. destruct p.
 change (reverse_tri (jglue n q) 1 (concat_p1 (jglue n q)) 1=concat_p1 (jglue n q)).
 generalize (jglue n q). generalize (joinr (A:=N) q). intros z t. destruct t. reflexivity.
Defined.
Section Axial.
Context {N A D:Type}(a:A).
Local Notation turn := (equiv_trijoin_twist N A D).
Local Notation rim := (functor_join (idmap:N->N) (@joinr A D)).
Local Notation actual := (TrijoinPolarMeridian.TrijoinPolarMeridian.axial a).
Local Notation geom := (@MixedPolarMeridian.MixedPolarMeridian.axial N A D a).
Definition arc :forall z:Join N D, @joinr N (Join A D) (joinl a)=rim z.
Proof.
 let c:=eval cbv beta iota zeta delta [trijoin_twist trijoin_rec] in (trijoin_twist A N D) in
 lazymatch c with @Join_rec _ _ _ _ _ ?edge=>exact (edge a) end.
Defined.
Definition reads (z:Join N D):actual z=(arc z)^:=
 ap_V turn^-1 (jglue a z) @ ap inverse (Join_rec_beta_jglue _ _ _ a z).
Definition compare (z:Join N D):(arc z)^=geom z.
Proof.
 revert z. snapply Join_ind.
 - intro n. apply inv_V.
 - intro d. exact (ap_V (@joinr N (Join A D)) (jglue a d))^.
 - intros n d. eapply (PolarMeridianCoherence.PolarMeridianCoherence.along rim _ arc geom).
   + let raw:=eval cbv beta iota zeta delta [arc] in arc in
     lazymatch raw with @Join_ind ?B ?C ?F ?L ?R ?E=>exact (@Join_ind_beta_jglue B C F L R E n d) end.
   + let raw:=eval cbv beta iota zeta delta [MixedPolarMeridian.MixedPolarMeridian.axial MixedPolarMeridian.MixedPolarMeridian.path] in (geom (joinl n)) in
     lazymatch raw with context[@Join_ind ?B ?C ?F ?L ?R ?E]=>exact (@Join_ind_beta_jglue B C F L R E n d) end.
   + pose proof (inv_rule rim (jglue n d) (jglue n (joinl a)) (ap (@joinr N (Join A D)) (jglue a d))
       (functor_join_beta_jglue (idmap:N->N) (@joinr A D) n d) (triangle_v n (jglue a d))
       (ap_V joinr (jglue a d))^) as h.
     unfold PolarMeridianCoherence.PolarMeridianCoherence.in_rule in h.
     rewrite (reverse_join n (jglue a d)) in h. exact h.
Defined.
Definition axial (z:Join N D):actual z=geom z := reads z @ compare z.
End Axial.
End AxialMeridianComparison.
