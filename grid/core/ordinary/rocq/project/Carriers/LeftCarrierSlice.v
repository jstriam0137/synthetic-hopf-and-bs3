(** The left-axis computation after projecting the actual height-15
    source chart to the ten stages read by the target carrier. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.SectionRestriction
  Geometry.GridBoxes Geometry.GridRegions Cochains.RegionCovers Geometry.ActiveGrid Geometry.ActiveUnitInclusions
  Geometry.ActiveLeftEvaluation Carriers.UnitSliceEquivalences Geometry.SmallActiveCharts Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.

Section Left.
  Context `{Funext} (d : nat) (bound : (d <= 7)%nat) (X : Type0).
  Local Notation pr := (@proper_face 16).
  Local Notation le := (@face 16).
  Local Notation weak := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation Sph := (Sphere d).
  Local Notation left := (active_left_unit_carrier_chart d bound X).
  Local Notation pull := (res10 pr le weak rk (active_left_into_product d)).
  Definition active_left_carrier_slice (L : Type0) (loops : uniform_loops X L) (g : Sph * Sph -> X) :
    pull (small_active_product_chart d bound X g).1.1.1.1.1 = left (fun x => g (South,x)).
  Proof.
    exact (ap (fun s => s.1.1.1.1.1.1.1) (active_left_chart_readback d bound X L loops g)).
  Defined.
End Left.
