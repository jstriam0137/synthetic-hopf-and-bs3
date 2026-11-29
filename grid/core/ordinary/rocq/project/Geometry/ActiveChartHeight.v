(** Truncation in each public active chart is projection from the
    corresponding full wall chart, with the same sphere coordinates. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Geometry.SmallActiveCharts Geometry.ActiveGrid Geometry.PinnedCarrierCharts
  Cochains.SectionHeight Cochains.SectionRestriction.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Section Height.
  Context `{Funext} (d : nat) (bound : (d <= 7)%nat) (X : Type0).
  Local Notation m := (active_input_pattern d).
  Definition active_product_height (g : Sphere d * Sphere d -> X) :
    small_active_product_chart d bound X g =
      (small_pinned_product_grid_chart 8 8 127 m m (_ : (16 < 17)%nat)
        d d (active_input_dimension d bound) (active_input_dimension d bound) X g).1.1 := idpath.
  Local Opaque pinned_sphere_grid_chart.
  Definition active_target_height (g : Sphere d -> X) :
    small_active_target_carrier_chart d bound X g = (small_active_target_chart d bound X g).1.1.1.1.1.1.1.
  Proof.
    unfold active_target_chart, active_target_carrier_chart, pinned_sphere_carrier_chart.
    reflexivity.
  Defined.
End Height.
