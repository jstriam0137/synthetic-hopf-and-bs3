(** One sixteen-coordinate geometry for every sphere dimension 0--7.
    The recursive coordinate pattern, rather than a dimension case split,
    fixes all unused axes.  No multiplication or H-space is an input. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.SectionRestriction
  Geometry.GridBoxes Cochains.RegionCovers Geometry.GridRegions Geometry.GridBlocks
  Homotopy.GridChartNormalization Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.PinnedCarrierCharts.
Unset Allow StrictProp.
Local Open Scope nat_scope.

Local Set Universe Minimization ToSet.

Fixpoint initial_free_axes (n free pin : nat) : GridAxisPattern n :=
  match n with
  | O => tt
  | S n => match free with
      | O => (FixedAxis pin, initial_free_axes n 0 pin)
      | S k => (FreeAxis, initial_free_axes n k pin)
      end
  end.

Definition initial_fixed_dimension n pin :
  pattern_dimension n (initial_free_axes n 0 pin) = 0.
Proof. induction n; [reflexivity|exact IHn]. Defined.

Definition initial_free_dimension n : forall free pin, free <= n ->
  pattern_dimension n (initial_free_axes n free pin) = free.
Proof.
  induction n as [|n IH]; intros free pin bound; destruct free as [|free].
  - reflexivity.
  - exact (Empty_rec (lt_irrefl 0 (leq_trans (leq_succ (leq_zero_l free)) bound))).
  - apply initial_fixed_dimension.
  - exact (ap S (IH free pin (leq_pred' bound))).
Defined.

Definition pattern_join_dimension n m (left : GridAxisPattern n) (right : GridAxisPattern m) :
  pattern_dimension (n+m) (join_blocks n m left right)
    = pattern_dimension n left + pattern_dimension m right.
Proof.
  induction n as [|n IH]; [reflexivity|].
  destruct left as [mode tail]. destruct mode.
  - exact (ap S (IH tail)).
  - exact (IH tail).
Defined.

Definition active_input_pattern d : GridAxisPattern 8 := initial_free_axes 8 (S d) 64.
Definition active_unit_pattern : GridAxisPattern 8 :=
  (FixedAxis 128, initial_free_axes 7 0 64).
Definition active_target_pattern d : GridAxisPattern 16 :=
  join_blocks 8 8 (active_input_pattern d) active_unit_pattern.
Definition active_left_unit_pattern d : GridAxisPattern 16 :=
  join_blocks 8 8 active_unit_pattern (active_input_pattern d).

Definition active_input_dimension d (bound : d <= 7) :
  pattern_dimension 8 (active_input_pattern d) = S d :=
  initial_free_dimension 8 (S d) 64 (leq_succ bound).
Definition active_unit_dimension : pattern_dimension 8 active_unit_pattern = 0 := idpath.
Definition active_target_dimension d (bound : d <= 7) :
  pattern_dimension 16 (active_target_pattern d) = S d.
Proof.
  refine (pattern_join_dimension 8 8 _ _ @ _).
  rewrite active_unit_dimension, nat_add_zero_r. apply active_input_dimension. exact bound.
Defined.
Definition active_left_unit_dimension d (bound : d <= 7) :
  pattern_dimension 16 (active_left_unit_pattern d) = S d.
Proof.
  refine (pattern_join_dimension 8 8 _ _ @ _).
  rewrite active_unit_dimension. exact (active_input_dimension d bound).
Defined.

Definition active_product_region d :=
  pinned_product_boundary 8 8 127 (active_input_pattern d) (active_input_pattern d).
Definition active_target_region d := pinned_cube_boundary 16 127 (active_target_pattern d).
Definition active_left_unit_region d := pinned_cube_boundary 16 127 (active_left_unit_pattern d).

Definition active_target_chart `{Funext} d (bound : d <= 7) (X : Type0) :=
  pinned_sphere_grid_chart 16 127 (active_target_pattern d) (_ : 16 < 17)
    d (active_target_dimension d bound) X.
Definition active_target_constant `{Funext} d (bound : d <= 7) (X : Type0) x :
  active_target_chart d bound X (fun _ => x) =
    const17 (@proper_face 16) (@face 16) (grid_weaken 16) (cell_dim 16)
      (region_member (active_target_region d)) x :=
  pinned_sphere_grid_constant 16 127 (active_target_pattern d) (_ : 16 < 17)
    d (active_target_dimension d bound) X x.

Definition active_product_chart `{Funext} d (bound : d <= 7) (X : Type0) :=
  pinned_product_carrier_chart 8 8 127 (active_input_pattern d) (active_input_pattern d)
    (_ : 16 < 17) d d (active_input_dimension d bound) (active_input_dimension d bound)
    (lt_leq_lt_trans (nat_add_monotone bound bound) (_ : 14 < 15)) X.
Definition active_target_carrier_chart `{Funext} d (bound : d <= 7) (X : Type0) :=
  pinned_sphere_carrier_chart 16 127 (active_target_pattern d) (_ : 16 < 17)
    d (active_target_dimension d bound) (lt_leq_lt_trans bound (_ : 7 < 10)) X.


