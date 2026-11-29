(** Pole equations abstracted before specializing to a wall system. *)
From HoTT Require Import Basics Types Limits.Pullback Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.RegionCovers Cochains.SuspensionStages.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Poles.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0)
    {U : DecidableRegion inclusive} (W : BinaryRegionCover U) {Z P : Type0}
    (G : SuspensionStage proper inclusive weaken rank X W Z P).
  Local Notation res := (restrict_region_sections17 proper inclusive weaken rank X).
  Local Notation chart := (equiv_suspension_sections proper inclusive weaken rank ident X G).
  Local Notation ref := (stage_reference proper inclusive weaken rank X W Z P G).
  Local Notation sq := (cover_square proper inclusive weaken rank X W).
  Local Notation pb := (cover_pullback proper inclusive weaken rank ident X W).
  Definition stage_south (f : Susp@{Set} Z -> P) :
    res (cover_ru W) (chart f) = res (cover_ru W) (ref (f South)) :=
    ap pullback_pr2 (eisretr (equiv_ispullback sq pb) _).
  Definition stage_north (f : Susp@{Set} Z -> P) :
    res (cover_lu W) (chart f) = res (cover_lu W) (ref (f North)) :=
    ap pullback_pr1 (eisretr (equiv_ispullback sq pb) _).
End Poles.
