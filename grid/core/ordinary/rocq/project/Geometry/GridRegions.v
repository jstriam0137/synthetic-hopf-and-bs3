(** Rectangular grids as ordinary decidable regions, with no reflected
    strict sort and no enumeration of their cells. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.RegionCovers Cochains.SectionRestriction
  Cochains.BoxSections Geometry.DoubleWallModel.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Definition grid_weaken n (p q : grid_cell n) : proper_face p q -> face p q := fst.

Definition grid_cell_dimension_le n (p : grid_cell n) : cell_dim n p <= n.
Proof.
  induction n as [|k IH]; [exact (leq_refl _)|].
  destruct p as [[a []] p]; cbn.
  - exact (leq_succ (IH p)).
  - exact (leq_succ_r (IH p)).
Defined.

Definition grid_box_region n (r : grid_box n) : DecidableRegion (@face n).
Proof.
  refine (@Build_DecidableRegion (grid_cell n) (@face n) (fun p => in_box n p r) _ _ _).
  - intro p. exact (decidable_in_box n p r).
  - intros p q h u. exact (box_downward n p q r h u).
Defined.

Section Solid.
  Context `{Funext} (n : nat) (bound : n < 17) (X : Type0).
  Local Notation solid := (solid_room (@proper_face n) (@face n)
    (grid_weaken n) (cell_dim n) X).
  Local Notation res := (restrict_region_sections17 (@proper_face n) (@face n)
    (grid_weaken n) (cell_dim n) X).

  Definition grid_box_solid r (valid : valid_box n r)
    : solid (grid_box_region n r).
  Proof.
    apply (solid_box n r valid).
    intros p _. exact (lt_leq_lt_trans (grid_cell_dimension_le n p) bound).
  Defined.

  Definition matched_box_solid (b : DecidableRegion (@face n)) (r : grid_box n)
    (valid : valid_box n r) (matches : forall p, region_member b p <-> in_box n p r)
    : solid b.
  Proof.
    pose (j := (fun p => fst (matches p)) : region_inclusion b (grid_box_region n r)).
    pose (back := (fun p => snd (matches p)) : region_inclusion (grid_box_region n r) b).
    pose (e := same_room_restriction (@proper_face n) (@face n)
      (grid_weaken n) (cell_dim n) (face_reflexive n) X j back).
    exact (@isequiv_compose _ _ _ (box_constant n r X)
      (grid_box_solid r valid) (res j) e).
  Defined.
End Solid.

