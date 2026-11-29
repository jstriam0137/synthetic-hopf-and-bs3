(** The compatibility cube for a map between two region covers. *)
From HoTT Require Import Basics Types Limits.Pullback.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore
  Cochains.SectionRestriction Cochains.RestrictionCoherence Cochains.RegionCovers.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Cube.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat) (X : Type0).
  Local Notation sec U := (region_sections17 proper inclusive weaken rank X U).
  Local Notation res := (restrict_region_sections17 proper inclusive weaken rank X).
  Local Notation rp := (restriction_path proper inclusive weaken rank X).
  Local Notation sq := (cover_square proper inclusive weaken rank X).
  Context {U V : DecidableRegion inclusive} (c : BinaryRegionCover U) (d : BinaryRegionCover V)
    (inside : region_inclusion V U)
    (on_l : region_inclusion (cover_left d) (cover_left c))
    (on_r : region_inclusion (cover_right d) (cover_right c))
    (on_i : region_inclusion (cover_overlap d) (cover_overlap c)).

  Definition restriction_cube (s : sec U) :
    (rp (fun p u => on_l p (cover_il d p u))
        (fun p u => cover_il c p (on_i p u)) (res (cover_lu c) s) @
      (ap (res on_i) (sq c s) @
        (rp (fun p u => on_r p (cover_ir d p u))
            (fun p u => cover_ir c p (on_i p u)) (res (cover_ru c) s))^)) @
      ap (res (cover_ir d))
        (rp (fun p u => cover_ru c p (on_r p u))
            (fun p u => inside p (cover_ru d p u)) s) =
      ap (res (cover_il d))
        (rp (fun p u => cover_lu c p (on_l p u))
            (fun p u => inside p (cover_lu d p u)) s) @ sq d (res inside s).
  Proof.
    unfold cover_square, restrict_region_sections17.
    Local Opaque cochain17 res17 restriction_path.
    rewrite (restriction_path_source proper inclusive weaken rank X
      (propV := region_prop V) (propW := region_prop U)
      (fun p u => cover_lu d p (cover_il d p u))
      (fun p u => cover_ru d p (cover_ir d p u)) inside s).
    rewrite (restriction_path_source proper inclusive weaken rank X
      (propV := region_prop (cover_left c)) (propW := region_prop U)
      (fun p u => on_l p (cover_il d p u))
      (fun p u => cover_il c p (on_i p u)) (cover_lu c) s).
    rewrite (restriction_path_source proper inclusive weaken rank X
      (propV := region_prop (cover_right c)) (propW := region_prop U)
      (fun p u => on_r p (cover_ir d p u))
      (fun p u => cover_ir c p (on_i p u)) (cover_ru c) s).
    rewrite (restriction_path_target proper inclusive weaken rank X (propW := region_prop U) on_i
      (fun p u => cover_lu c p (cover_il c p u))
      (fun p u => cover_ru c p (cover_ir c p u)) s).
    rewrite (restriction_path_target proper inclusive weaken rank X (propW := region_prop U) (cover_ir d)
      (fun p u => cover_ru c p (on_r p u))
      (fun p u => inside p (cover_ru d p u)) s).
    rewrite (restriction_path_target proper inclusive weaken rank X (propW := region_prop U) (cover_il d)
      (fun p u => cover_lu c p (on_l p u))
      (fun p u => inside p (cover_lu d p u)) s).
    rewrite (restriction_path_inverse proper inclusive weaken rank X (propV := region_prop U)
      (fun p u => cover_ru c p (on_r p (cover_ir d p u)))
      (fun p u => cover_ru c p (cover_ir c p (on_i p u))) s).
    exact (restriction_path_four_two proper inclusive weaken rank X
      (propV := region_prop U) _ _ _ _ _ _ s).
  Defined.
End Cube.

