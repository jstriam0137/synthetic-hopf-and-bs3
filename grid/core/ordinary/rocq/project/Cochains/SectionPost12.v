(** Coefficient maps on ordinary cochains through height 17.
    Explicit typed transports reuse the preceding equalities, avoiding
    repeated inference of the same large boundary conversions. All these
    witnesses compute to reflexivity; no opaque cast or new axiom is used. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.CochainMatching Cochains.SectionRestriction.
From SyntheticHopf Require Export Cochains.SectionPost11.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Section Post.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).


  Definition post12 {A B : Type0} (U : Reg) (f : A -> B)
    (s : cochain12@{Set Set} pr le weak rank U A) : cochain12@{Set Set} pr le weak rank U B :=
    (post11 pr le weak rank U f s.1; fun p r u =>
      (f (s.2 p r u).1;
       transport_two (@paths@{Set} (cochain11@{Set} pr le weak rank (Below p) B))
         (post_restrict11 pr le weak rank (include_faces pr le weak u) f s.1)
         (post_constant11 pr le weak rank (Below p) f (s.2 p r u).1)
         (ap (post11 pr le weak rank (Below p) f) (s.2 p r u).2))).

  (** Move the entire lower section together with its comparison to the constant. *)
  Local Definition extend_point12 {B : Type0} (U : Reg) (b : B)
    (z : {s : cochain11@{Set} pr le weak rank U B &
      s = const11@{Set} pr le weak rank U b}) :
    cochain12@{Set Set} pr le weak rank U B :=
    (z.1; fun p r u => (b; ap (@res11@{Set} C pr le weak rank (Below p) U
      (include_faces pr le weak u) B) z.2)).

  Definition post_constant12 {A B : Type0} (U : Reg) (f : A -> B) (x : A)
    : post12 U f (const12@{Set Set} pr le weak rank U x) = const12@{Set Set} pr le weak rank U (f x)
    := ap (extend_point12 U (f x)) (path_basedpaths' (post_constant11 pr le weak rank U f x))^.
  Definition post_restrict12 {A B : Type0} {U V : Reg}
    (j : forall p, U p -> V p) (f : A -> B) (s : cochain12@{Set Set} pr le weak rank V A)
    : post12 U f (res12@{Set Set} pr le weak rank j s)
      = res12@{Set Set} pr le weak rank j (post12 V f s) := idpath.
End Post.
