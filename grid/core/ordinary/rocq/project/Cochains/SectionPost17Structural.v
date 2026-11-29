(** Height 17 over the structurally normalized terminal-source coefficient
    action. Both the action and its normalization use the standard Funext. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.CochainMatching Cochains.SectionRestriction Cochains.CoefficientConstant.
From SyntheticHopf Require Export Cochains.SectionPost16.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Post.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).


  Context `{Funext}.
  Definition post17 {A B : Type0} (U : Reg) (f : A -> B)
    (s : cochain17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U A) : cochain17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U B :=
    (post16 pr le weak rank U f s.1; fun p r u =>
      (f (s.2 p r u).1;
       transport_two (@paths@{Set} (cochain16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank (Below p) B))
         (post_restrict16 pr le weak rank (include_faces pr le weak u) f s.1)
         (post_constant16 pr le weak rank (Below p) f (s.2 p r u).1)
         (ap (post16 pr le weak rank (Below p) f) (s.2 p r u).2))).

  Definition post_constant17 {A B : Type0} (U : Reg) (f : A -> B) (x : A)
    : post17 U f (const17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U x) = const17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U (f x)
    .
  Proof.
    apply (path_sigma' _ (post_constant16 pr le weak rank U f x)).
    apply path_forall. intro p.
    refine (transport_forall_constant _ _ _ @ _).
    apply path_forall. intro r.
    refine (transport_forall_constant _ _ _ @ _).
    apply path_forall. intro u.
    refine (transport_forall_constant _ _ _ @ _).
    exact (transport_constant_cell
      (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank (Below p) U (include_faces pr le weak u) B)
      (@const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank (Below p) B)
      (post_constant16 pr le weak rank U f x) (f x)
      (post_restrict16 pr le weak rank (include_faces pr le weak u) f
        (const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U x))
      (post_constant16 pr le weak rank (Below p) f x) idpath
      (coefficient_constant_naturality16 pr le weak rank (include_faces pr le weak u) f x)).
  Defined.
End Post.

Section Restriction.
  Context `{Funext}.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).
  Local Notation low := (cochain16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank).
  Local Notation high := (cochain17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank).
  Local Notation res := (res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank).
  Local Notation post := (post16 pr le weak rank).
  Local Notation beta := (post_restrict16 pr le weak rank).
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
         (t.2 p u) (post_constant16 pr le weak rank (Below p) f (s.2 p r (image u)).1)
         (ap (post (Below p) f) (s.2 p r (image u)).2))).
  Definition post_restrict17 :
    post17 pr le weak rank U f (res17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank j s) =
      res17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank j (post17 pr le weak rank V f s) :=
    ap encode lower_comparison.
End Restriction.

