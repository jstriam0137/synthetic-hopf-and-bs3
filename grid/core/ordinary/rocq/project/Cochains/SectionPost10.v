(** Coefficient maps on ordinary cochains through height 17.
    Explicit typed transports reuse the preceding equalities, avoiding
    repeated inference of the same large boundary conversions. All these
    witnesses compute to reflexivity; no opaque cast or new axiom is used. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.CochainMatching Cochains.SectionRestriction.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Post.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).

  Definition post_constant10 {A B : Type0} (U : Reg) (f : A -> B) (x : A)
    : post10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U f (const10@{Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U x) = const10@{Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U (f x)
    := idpath.
  Definition post_restrict10 {A B : Type0} {U V : Reg}
    (j : forall p, U p -> V p) (f : A -> B) (s : cochain10@{Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank V A)
    : post10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U f (res10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank j s)
      = res10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank j (post10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank V f s) := idpath.
End Post.
