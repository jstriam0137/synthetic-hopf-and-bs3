(** The right-axis computation after projecting the actual height-15
    source chart to the ten stages read by the target carrier. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.SectionRestriction
  Geometry.GridBoxes Geometry.GridRegions Cochains.RegionCovers Geometry.ActiveGrid Geometry.ActiveUnitInclusions
  Geometry.ActiveUnitEvaluation Carriers.UnitSliceEquivalences.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.

Section Right.
  Context `{Funext} (d : nat) (bound : (d <= 7)%nat) (X : Type0).
  Local Notation pr := (@proper_face 16).
  Local Notation le := (@face 16).
  Local Notation weak := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation Sph := (Sphere d).
  Local Notation right := (active_right_unit_carrier_chart d bound X).
  Local Notation pull := (res10 pr le weak rk (active_right_into_product d)).
  Definition active_right_carrier_slice (g : Sph * Sph -> X) :
    pull (active_product_chart d bound X g).1.1.1.1.1 = right (fun x => g (x,South)).
  Proof.
    exact (ap (fun s => s.1.1.1.1.1.1.1) (active_right_chart_readback d bound X g)).
  Defined.
End Right.
