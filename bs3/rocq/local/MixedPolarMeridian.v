From HoTT Require Import Basics Types.
From HoTT.Homotopy Require Import Join.
Require ThreeRayPolarRadius.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module MixedPolarMeridian.
Section Cone.
Context {N D Q:Type}(v:D->Q)(q:Q)(m:forall d,v d=q).
Definition path (z:Join N D):functor_join (idmap:N->N) v z=joinr q.
Proof.
 revert z. snapply Join_ind.
 - intro n. exact (jglue n q).
 - intro d. exact (ap (@joinr N Q) (m d)).
 - intros n d. refine (@transport_paths_Fl _ _ (functor_join (idmap:N->N) v) _ _ _ _ _ @ _).
   apply moveR_Vp. symmetry. refine (whiskerR (functor_join_beta_jglue (idmap:N->N) v n d) _ @ _).
   exact (triangle_v n (m d)).
Defined.
End Cone.
Definition axial {N A D:Type}(a:A):forall z:Join N D,functor_join (idmap:N->N) (@joinr A D) z=joinr(joinl a):=
 path (@joinr A D) (joinl a) (fun d=>(jglue a d)^).
Definition diagonal {N A D:Type}(d:D):forall z:Join N A,functor_join (idmap:N->N) (@joinl A D) z=joinr(joinr d):=
 path (@joinl A D) (joinr d) (fun a=>jglue a d).
End MixedPolarMeridian.
