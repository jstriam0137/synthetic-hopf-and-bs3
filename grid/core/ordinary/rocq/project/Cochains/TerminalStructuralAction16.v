(** Rank-16 coefficient operation and strict restriction computation.
    The constant proof is provided by the terminal-region module. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.CochainMatching Cochains.SectionRestriction.
From SyntheticHopf Require Export Cochains.SectionPost15.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Post.
  Context `{Funext}.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).


  Definition post16 {A B : Type0} (U : Reg) (f : A -> B)
    (s : cochain16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U A) : cochain16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U B :=
    (post15 pr le weak rank U f s.1; fun p r u =>
      (f (s.2 p r u).1;
       transport_two (@paths@{Set} (cochain15@{Set Set Set Set Set} pr le weak rank (Below p) B))
         (post_restrict15 pr le weak rank (include_faces pr le weak u) f s.1)
         (post_constant15 pr le weak rank (Below p) f (s.2 p r u).1)
         (ap (post15 pr le weak rank (Below p) f) (s.2 p r u).2))).

End Post.

Section Restriction.
  Context `{Funext}.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).
  Local Notation low := (cochain15@{Set Set Set Set Set} pr le weak rank).
  Local Notation high := (cochain16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank).
  Local Notation res := (res15@{Set Set Set Set Set} pr le weak rank).
  Local Notation post := (post15 pr le weak rank).
  Local Notation beta := (post_restrict15 pr le weak rank).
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
         (t.2 p u) (post_constant15 pr le weak rank (Below p) f (s.2 p r (image u)).1)
         (ap (post (Below p) f) (s.2 p r (image u)).2))).
  Definition post_restrict16 :
    post16 pr le weak rank U f (res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank j s) =
      res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank j (post16 pr le weak rank V f s) :=
    ap encode lower_comparison.
End Restriction.

