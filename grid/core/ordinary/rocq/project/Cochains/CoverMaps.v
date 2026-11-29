(** Maps of ordinary cover pullbacks, with the full cube retained. *)
From HoTT Require Import Basics Types Limits.Pullback.
From SyntheticHopf Require Import Cochains.SectionRestriction Cochains.RegionCovers
  Cochains.RestrictionCoherence Cochains.RestrictionCube Cochains.SuspensionMeridians.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Maps.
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

  Definition cover_left_natural (s : sec (cover_left c))
    : res (cover_il d) (res on_l s) = res on_i (res (cover_il c) s) :=
    rp (fun p u => on_l p (cover_il d p u)) (fun p u => cover_il c p (on_i p u)) s.
  Definition cover_right_natural (s : sec (cover_right c))
    : res (cover_ir d) (res on_r s) = res on_i (res (cover_ir c) s) :=
    rp (fun p u => on_r p (cover_ir d p u)) (fun p u => cover_ir c p (on_i p u)) s.

  Local Opaque cochain17 res17.
  Definition cover_map : Pullback (res (cover_il c)) (res (cover_ir c)) ->
      Pullback (res (cover_il d)) (res (cover_ir d)) :=
    functor_pullback (res (cover_il c)) (res (cover_ir c))
      (res (cover_il d)) (res (cover_ir d)) (res on_i) (res on_l) (res on_r)
      cover_left_natural cover_right_natural.
  Local Transparent cochain17 res17.

  Definition cover_map_natural (s : sec U)
    : cover_map (pullback_corec (sq c) s) = pullback_corec (sq d) (res inside s).
  Proof.
    refine (Cochains.SuspensionMeridians.marked_pullback (res (cover_il d)) (res (cover_ir d))
      (rp (fun p u => cover_lu c p (on_l p u))
          (fun p u => inside p (cover_lu d p u)) s)
      (rp (fun p u => cover_ru c p (on_r p u))
          (fun p u => inside p (cover_ru d p u)) s) _ _ _).
    refine (((concat_p_pp (cover_left_natural (res (cover_lu c) s))
       (ap (res on_i) (sq c s))
       (cover_right_natural (res (cover_ru c) s))^)^ @@ 1) @ _).
    exact (restriction_cube proper inclusive weaken rank X c d inside on_l on_r on_i s).
  Defined.
End Maps.

