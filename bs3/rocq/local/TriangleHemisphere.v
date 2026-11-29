From HoTT Require Import Basics Types Truncations.
From HoTT.Homotopy Require Import Join.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Module TriangleHemisphere.
Section Signs.
Context {N A D:Type}(n:N).
Definition include : Join Unit (Join A D)->Join N (Join A D) :=
  functor_join (fun _=>n) idmap.
Definition closed `{Funext} : Contr (Join Unit (Join A D)) := _.
Local Notation small := (equiv_trijoin_twist Unit A D).
Local Notation big := (equiv_trijoin_twist N A D).
Local Notation arm := (functor_join (fun _:Unit=>n) (idmap:D->D)).
Definition put (z:Join A (Join Unit D)) : big^-1 (functor_join idmap arm z) = include (small^-1 z).
Proof.
 apply (equiv_inj big). refine (eisretr big _ @ _).
 pose (u:=small^-1 z).
 refine (ap (functor_join idmap arm) (eisretr small z)^ @ (trijoin_twist_nat (fun _:Unit=>n) (idmap:A->A) (idmap:D->D) u)^ @ _).
 exact (ap big (functor2_join (fun _=>1) (fun w=>functor_join_idmap w) u)).
Defined.
Context {Q:Type}(s:A)(f:Q->Join N D)(r:forall x,joinl n=f x).
Definition small_angle : Q->Join Unit D := fun _=>joinl tt.
Definition lifted (x:Join Unit Q):Join Unit (Join A D) :=
  small^-1 (functor_join (fun _=>s) small_angle x).
Definition lands_in_half (x:Join Unit Q):
  big^-1 (functor_join (fun _=>s) f x)=include (lifted x).
Proof.
 refine (ap big^-1 (functor2_join (fun _=>1) (fun q=>(r q)^) x) @ _).
 refine (ap big^-1 (functor_join_compose (fun _:Unit=>s) small_angle (idmap:A->A) arm x) @ _).
 apply put.
Defined.
End Signs.
Section Exchange.
Context {N A D:Type}(n:N).
Local Notation normal_map := (@include N A D n).
Local Notation swap := (functor_join (idmap:N->N) (join_sym D A)).
Local Notation local_swap := (functor_join (idmap:Unit->Unit) (join_sym D A)).
Definition exchange (z:Join Unit (Join D A)) : swap (@include N D A n z)=normal_map (local_swap z).
Proof.
 refine ((functor_join_compose (fun _:Unit=>n) (idmap:Join D A->Join D A) (idmap:N->N) (join_sym D A) z)^ @ _).
 exact (functor_join_compose (idmap:Unit->Unit) (join_sym D A) (fun _:Unit=>n) (idmap:Join A D->Join A D) z).
Defined.
End Exchange.
End TriangleHemisphere.
