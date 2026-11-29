(** Decidable lower-closed hProp regions and their ordinary excision squares. *)
From HoTT Require Import Basics Types Limits.Pullback.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.Incidence Cochains.Regions
  Cochains.RestrictionCoherence Cochains.SectionStageExcision.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Record DecidableRegion {C : Type0} (inclusive : C -> C -> Type0) := {
  region_member : C -> Type0;
  region_prop : forall p, IsHProp (region_member p);
  region_decision : forall p, Decidable (region_member p);
  region_closed : forall p q, inclusive p q -> region_member q -> region_member p
}.
Arguments region_member {_ _} _ _.
Arguments region_prop {_ _} _ _.
Arguments region_decision {_ _} _ _.
Arguments region_closed {_ _} _ _ _ _ _.
#[export] Existing Instance region_prop.

Definition region_inclusion {C : Type0} {le : C -> C -> Type0}
  (U V : DecidableRegion le) := predicate_inclusion (region_member U) (region_member V).

Record BinaryRegionCover {C : Type0} {le : C -> C -> Type0} (U : DecidableRegion le) := {
  cover_left : DecidableRegion le;
  cover_right : DecidableRegion le;
  cover_overlap : DecidableRegion le;
  cover_lu : region_inclusion cover_left U;
  cover_ru : region_inclusion cover_right U;
  cover_il : region_inclusion cover_overlap cover_left;
  cover_ir : region_inclusion cover_overlap cover_right;
  cover_both : forall p, region_member cover_left p -> region_member cover_right p ->
    region_member cover_overlap p;
  cover_choice : forall p, region_member U p ->
    region_member cover_left p + region_member cover_right p
}.
Arguments cover_left {_ _ _} _.
Arguments cover_right {_ _ _} _.
Arguments cover_overlap {_ _ _} _.
Arguments cover_lu {_ _ _} _ _ _.
Arguments cover_ru {_ _ _} _ _ _.
Arguments cover_il {_ _ _} _ _ _.
Arguments cover_ir {_ _ _} _ _ _.
Arguments cover_both {_ _ _} _ _ _ _.
Arguments cover_choice {_ _ _} _ _ _.

Section Covers.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Definition region_sections17 (U : DecidableRegion inclusive)
    := cochain17 proper inclusive weaken rank (region_member U) X.
  Definition restrict_region_sections17 {U V : DecidableRegion inclusive} (j : region_inclusion U V)
    := @res17 C proper inclusive weaken rank (region_member U) (region_member V) j X.

  Definition cover_square {U : DecidableRegion inclusive} (c : BinaryRegionCover U)
    (s : region_sections17 U)
    : restrict_region_sections17 (cover_il c) (restrict_region_sections17 (cover_lu c) s) =
      restrict_region_sections17 (cover_ir c) (restrict_region_sections17 (cover_ru c) s)
    := restriction_path proper inclusive weaken rank X
      (fun p i => cover_lu c p (cover_il c p i))
      (fun p i => cover_ru c p (cover_ir c p i)) s.

  Definition cover_pullback {U : DecidableRegion inclusive} (c : BinaryRegionCover U)
    : IsPullback (cover_square c).
  Proof.
    refine (excision17 proper inclusive weaken rank
      (region_member U) (region_member (cover_left c))
      (region_member (cover_right c)) (region_member (cover_overlap c))
      (cover_lu c) (cover_ru c) (cover_il c) (cover_ir c)
      (fun p l r q h => cover_both c q (l q h) (r q h)) _ _ _ X).
    - intros p nl nr u. destruct (cover_choice c p (u p (ident p))) as [l|r].
      + exact (nl (fun q h => region_closed (cover_left c) q p h l)).
      + exact (nr (fun q h => region_closed (cover_right c) q p h r)).
    - intro p. exact (certificate_decision inclusive (region_member (cover_left c))
        ident (region_closed (cover_left c)) p (region_decision (cover_left c) p)).
    - intro p. exact (certificate_decision inclusive (region_member (cover_right c))
        ident (region_closed (cover_right c)) p (region_decision (cover_right c) p)).
  Defined.
End Covers.

