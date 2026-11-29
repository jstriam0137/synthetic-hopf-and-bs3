(** The ordinary product chart preserves coefficient maps at the
    fifteen stages consumed by the finite carrier. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Cochains.GradedSections Geometry.GridBoxes Cochains.RegionCovers Geometry.GridRegions
  Cochains.SectionRestriction Cochains.SectionPost Geometry.ActiveGrid Geometry.SmallActiveCharts
  Geometry.PinnedCarrierCharts Geometry.ActiveChartHeight Cochains.ProductPost Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Height.
  Context `{Funext}.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rk : C -> nat)
    (U : C -> Type0) (X Y : Type0) (f : X -> Y).
  Local Notation sec A := (cochain17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rk U A).
  Definition coefficient_equality15 (s : sec X) (t : sec Y) (h : post17 pr le weak rk U f s = t) :
    post15 pr le weak rk U f s.1.1 = t.1.1 := ap (fun z : sec Y => z.1.1) h.
End Height.
Section Chart.
  Context `{Funext} (d : nat) (bound : (d <= 7)%nat) (X Y L : Type0)
    (loops : uniform_loops Y L) (f : X -> Y).
  Local Notation pr := (@proper_face 16).
  Local Notation le := (@face 16).
  Local Notation weak := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation U := (region_member (active_product_region d)).
  Local Notation m := (active_input_pattern d).
  Local Notation grid A := (small_pinned_product_grid_chart 8 8 127 m m (_ : (16 < 17)%nat)
    d d (active_input_dimension d bound) (active_input_dimension d bound) A).
  Local Opaque active_product_chart pinned_product_grid_chart post15 post17.
  Definition active_product_carrier_post (g : Sphere d * Sphere d -> X) :
    post15 pr le weak rk U f (small_active_product_chart d bound X g)
      = small_active_product_chart d bound Y (f o g).
  Proof.
    refine (ap (post15 pr le weak rk U f) (active_product_height d bound X g) @ _).
    refine (coefficient_equality15 pr le weak rk U X Y f (grid X g) (grid Y (f o g))
      (active_product_chart_post d bound X Y L loops f g) @ _).
    exact (active_product_height d bound Y (f o g))^.
  Defined.
End Chart.
