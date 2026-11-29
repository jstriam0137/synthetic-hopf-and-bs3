(** Coefficient maps on ordinary cochains through height 17.
    Explicit typed transports reuse the preceding equalities, avoiding
    repeated inference of the same large boundary conversions. All these
    witnesses compute to reflexivity; no opaque cast or new axiom is used. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.CochainMatching Cochains.SectionRestriction.
From SyntheticHopf Require Export Cochains.SectionPost14.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Post.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).


  Definition post15 {A B : Type0} (U : Reg) (f : A -> B)
    (s : cochain15@{Set Set Set Set Set} pr le weak rank U A) : cochain15@{Set Set Set Set Set} pr le weak rank U B :=
    (post14 pr le weak rank U f s.1; fun p r u =>
      (f (s.2 p r u).1;
       transport_two (@paths@{Set} (cochain14@{Set Set Set Set} pr le weak rank (Below p) B))
         (post_restrict14 pr le weak rank (include_faces pr le weak u) f s.1)
         (post_constant14 pr le weak rank (Below p) f (s.2 p r u).1)
         (ap (post14 pr le weak rank (Below p) f) (s.2 p r u).2))).

End Post.
Section Restriction.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).
  Local Notation low := (cochain14@{Set Set Set Set} pr le weak rank).
  Local Notation high := (cochain15@{Set Set Set Set Set} pr le weak rank).
  Local Notation res := (res14@{Set Set Set Set} pr le weak rank).
  Local Notation post := (post14 pr le weak rank).
  Local Notation beta := (post_restrict14 pr le weak rank).
  Context {A B : Type0} {U V : Reg} (j : forall p, U p -> V p)
    (f : A -> B) (s : high V A).
  Local Notation inc u := (include_faces pr le weak u).
  Local Notation image u := (map_certificate le j u).
  Definition face_comparisons (t : low U B) : Type0 :=
    forall p (u : certificate le U p),
      post (Below p) f (res (inc (image u)) s.1) = res (inc u) t.
  Definition Shape := {t : low U B & face_comparisons t}.
  Definition before : Shape :=
    (post U f (res j s.1); fun p u => beta (inc u) f (res j s.1)).
  Definition after : Shape :=
    (res j (post V f s.1); fun p u => beta (inc (image u)) f s.1).
  Definition lower_comparison : before = after.
  Proof.
    apply (path_sigma' _ (beta j f s.1)).
    exact (@idpath@{Set} _ after.2).
  Defined.
  Definition encode (t : Shape) : high U B :=
    (t.1; fun p r u =>
      (f (s.2 p r (image u)).1;
       transport_two (@paths@{Set} (low (Below p) B))
         (t.2 p u) (post_constant14 pr le weak rank (Below p) f (s.2 p r (image u)).1)
         (ap (post (Below p) f) (s.2 p r (image u)).2))).
  Definition post_restrict15 :
    post15 pr le weak rank U f (res15@{Set Set Set Set Set} pr le weak rank j s) =
      res15@{Set Set Set Set Set} pr le weak rank j (post15 pr le weak rank V f s) :=
    ap encode lower_comparison.
End Restriction.
