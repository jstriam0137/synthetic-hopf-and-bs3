(** Transport a cochain along composable region inclusions without
    expanding the seventeen-stage cochain or its proof fields. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.SectionRestriction Cochains.RegionCovers Cochains.RestrictionCoherence.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Chain.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat) (X : Type0).
  Local Notation Reg := (DecidableRegion le).
  Local Notation sec := (region_sections17 pr le weak rank X).
  Local Notation res := (restrict_region_sections17 pr le weak rank X).
  Local Notation compare := (restriction_path pr le weak rank X).
  Context {U V W : Reg} (f : region_inclusion U V) (g : region_inclusion V W)
    (h : region_inclusion U W).
  Definition restrict_along (s : sec W) : res f (res g s) = res h s :=
    restriction_composition17 pr le weak rank f g s
      @ compare (fun p t => g p (f p t)) h s.
End Chain.

