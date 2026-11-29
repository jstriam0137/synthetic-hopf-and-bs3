(** Coefficient maps on ordinary cochains through height 17.
    Explicit typed transports reuse the preceding equalities, avoiding
    repeated inference of the same large boundary conversions. All these
    witnesses compute to reflexivity; no opaque cast or new axiom is used. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.CochainMatching Cochains.SectionRestriction.
From SyntheticHopf Require Export Cochains.SectionPost13.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Post.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).


  Definition post14 {A B : Type0} (U : Reg) (f : A -> B)
    (s : cochain14@{Set Set Set Set} pr le weak rank U A) : cochain14@{Set Set Set Set} pr le weak rank U B :=
    (post13 pr le weak rank U f s.1; fun p r u =>
      (f (s.2 p r u).1;
       transport_two (@paths@{Set} (cochain13@{Set Set Set} pr le weak rank (Below p) B))
         (post_restrict13 pr le weak rank (include_faces pr le weak u) f s.1)
         (post_constant13 pr le weak rank (Below p) f (s.2 p r u).1)
         (ap (post13 pr le weak rank (Below p) f) (s.2 p r u).2))).

  (** Move the entire lower section together with its comparison to the constant. *)
  Local Definition extend_point14 {B : Type0} (U : Reg) (b : B)
    (z : {s : cochain13@{Set Set Set} pr le weak rank U B &
      s = const13@{Set Set Set} pr le weak rank U b}) :
    cochain14@{Set Set Set Set} pr le weak rank U B :=
    (z.1; fun p r u => (b; ap (@res13@{Set Set Set} C pr le weak rank (Below p) U
      (include_faces pr le weak u) B) z.2)).

  Definition post_constant14 {A B : Type0} (U : Reg) (f : A -> B) (x : A)
    : post14 U f (const14@{Set Set Set Set} pr le weak rank U x) = const14@{Set Set Set Set} pr le weak rank U (f x)
    := ap (extend_point14 U (f x)) (path_basedpaths' (post_constant13 pr le weak rank U f x))^.
  Definition post_restrict14 {A B : Type0} {U V : Reg}
    (j : forall p, U p -> V p) (f : A -> B) (s : cochain14@{Set Set Set Set} pr le weak rank V A)
    : post14 U f (res14@{Set Set Set Set} pr le weak rank j s)
      = res14@{Set Set Set Set} pr le weak rank j (post14 V f s) := idpath.
End Post.
