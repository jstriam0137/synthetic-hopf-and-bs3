(** Coefficient maps on ordinary cochains through height 17.
    Explicit typed transports reuse the preceding equalities, avoiding
    repeated inference of the same large boundary conversions. All these
    witnesses compute to reflexivity; no opaque cast or new axiom is used. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.CochainMatching Cochains.SectionRestriction.
From SyntheticHopf Require Export Cochains.SectionPost10.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Post.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).


  Definition post11 {A B : Type0} (U : Reg) (f : A -> B)
    (s : cochain11@{Set} pr le weak rank U A) : cochain11@{Set} pr le weak rank U B :=
    (post10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U f s.1; fun p r u =>
      (f (s.2 p r u).1;
       transport_two (@paths@{Set} (cochain10@{Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank (Below p) B))
         (post_restrict10 pr le weak rank (include_faces pr le weak u) f s.1)
         (post_constant10 pr le weak rank (Below p) f (s.2 p r u).1)
         (ap (post10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank (Below p) f) (s.2 p r u).2))).

  Definition post_constant11 {A B : Type0} (U : Reg) (f : A -> B) (x : A)
    : post11 U f (const11@{Set} pr le weak rank U x) = const11@{Set} pr le weak rank U (f x)
    := idpath.
  Definition post_restrict11 {A B : Type0} {U V : Reg}
    (j : forall p, U p -> V p) (f : A -> B) (s : cochain11@{Set} pr le weak rank V A)
    : post11 U f (res11@{Set} pr le weak rank j s)
      = res11@{Set} pr le weak rank j (post11 V f s) := idpath.
End Post.
