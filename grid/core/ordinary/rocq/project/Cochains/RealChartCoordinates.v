(** In the scalar mesh the high arithmetic face is South and the low
    face is North. These computations use the existing chart transports. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Geometry.GridBoxes Geometry.GridRectangles Geometry.GridBlocks
  Geometry.GridSphereCharts Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.PinnedCarrierCharts
  Geometry.ActiveGrid Geometry.ActiveSouth.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Definition real_chart_pole (b : Bool) : Sphere 0 := if b then South else North.
Definition real_chart_pole_equiv : Bool <~> Sphere 0.
Proof.
  refine (Build_Equiv _ _ real_chart_pole _).
  refine (isequiv_homotopic (equiv_S0_Bool^-1 oE equiv_negb) _).
  intros []; reflexivity.
Defined.

Section Changes.
  Context `{Funext} (bound : 0 <= 7) (X : Type0).
  Local Notation left := (active_left_coordinate 0 bound).
  Local Notation right := (active_right_coordinate 0 bound).
  Definition real_left_coordinate b : left (real_chart_pole b) = real_chart_pole b.
  Proof. destruct b; reflexivity. Defined.
  Definition real_right_coordinate b : right (real_chart_pole b) = real_chart_pole b.
  Proof. destruct b; reflexivity. Defined.
  Definition real_pair_coordinates (g : Sphere 0 * Sphere 0 -> X) b c :
    active_pair_coordinates 0 bound X g (real_chart_pole c) (real_chart_pole b)
      = g (real_chart_pole b,real_chart_pole c).
  Proof.
    exact (active_pair_coordinates_beta 0 bound X g (real_chart_pole b) (real_chart_pole c) @
      ap g (path_prod' (real_left_coordinate b) (real_right_coordinate c))).
  Defined.
  Local Notation m := (active_target_pattern 0).
  Local Notation count := (active_target_dimension 0 bound).
  Local Notation p := (pattern_sphere_index 16 m 0 count)^.
  Local Notation q := (pattern_sphere (@face 16) 127 16 m idmap (fun _ _ h => h))^.
  Local Notation domain a g := (equiv_path _ _ (ap (fun T : Type0 => T -> X) a) g).
  Definition real_target_coordinates (g : Sphere 0 -> X) := domain q (domain p g).
  Definition real_target_pole_coordinates (g : Sphere 0 -> X) b :
    real_target_coordinates g (real_chart_pole b) = g (real_chart_pole b).
  Proof.
    unfold real_target_coordinates, pattern_sphere_index.
    rewrite (@path_ishprop _ _ count idpath). destruct b; reflexivity.
  Defined.
End Changes.


