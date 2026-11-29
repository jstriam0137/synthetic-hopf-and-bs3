(** The forward function of the normalized two-zone reader. All
    inclusions used in the arithmetic operation are produced by the
    same finite carrier and its local solidity proof. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Carriers.CollageInversion15 Cochains.SourceComparison15 Carriers.CarrierRestrictionData2
  Carriers.OctonionCarrierCore Carriers.ArithmeticCollage Carriers.ArithmeticCarrier Geometry.ActiveGrid
  Geometry.SmallActiveCharts Algebra.FiniteAlgebra Cochains.RegionCovers.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.

Section Value.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (ident : forall p, coll_le G p p)
    (inside : forall q p, coll_pr G q p -> region_inclusion (coll_target G q) (coll_target G p))
    (solid : forall p, IsEquiv@{Set Set} (collage_const0@{Set Set Set Set Set Set Set Set Set Set Set} G X (proper_region@{Set Set Set Set} (coll_pr G) p) (coll_target G p))).
  Context (U : C -> Type0) (V : DecidableRegion (coll_tl G)) (image : CarrierImage (coll_tl G) (coll_target G) U V).
  Local Notation input := (Build_Equiv@{Set Set} _ _ (collage_target15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V) (collage_target_equiv15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X solid U V)).
  Local Notation output := (Build_Equiv@{Set Set} _ _ (shadow_lift15@{Set Set Set Set Set Set} G X U V) (shadow_lift_equiv15@{Set Set Set Set Set Set} G X ident inside U V image)).
  Definition collage_value15 : collage0@{Set Set Set Set Set Set Set Set Set Set Set} G X U V -> cochain15@{Set Set Set Set Set} (coll_pr G) (coll_le G) (coll_weak G) (coll_rank G) U X :=
    output^-1 o collage_shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V o input^-1.
End Value.

Section Arithmetic.
  Context `{Funext} (a : HopfAlgebra).
  Local Notation d := (algebra_dimension a).
  Definition arithmetic_collage_forward (X : Type0) :=
    collage_value15 (arithmetic_collage_geometry a) X arithmetic_collage_identity
      (arithmetic_collage_inside a) (output_solid a X)
      (region_member (active_product_region d)) (active_target_region d) (arithmetic_collage_image a).
  Definition arithmetic_collage_value (xy : Sphere d * Sphere d) : Sphere d :=
    (small_active_product_chart d (algebra_dimension_bound a) (Sphere d))^-1
      (arithmetic_collage_forward (Sphere d)
        (small_active_target_chart d (algebra_dimension_bound a) (Sphere d) idmap)) xy.
End Arithmetic.
