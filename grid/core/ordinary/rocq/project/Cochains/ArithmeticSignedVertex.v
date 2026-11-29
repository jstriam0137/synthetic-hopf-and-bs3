(** All four input pairs on the actual common collage multiplication at
    the real row. The input/output vertices lie in the actual carrier. *)
From HoTT Require Import Basics Types Pointed HFiber Truncations Spaces.Spheres
  Homotopy.Suspension Homotopy.HSpace.Core Homotopy.HSpace.Coherent.
From SyntheticHopf Require Import Carriers.CollageValue15 Carriers.CollageSmallReadVertex Carriers.ArithmeticCollage
  Carriers.CollageInversion15 Cochains.SourceComparison15 Algebra.FiniteAlgebra Geometry.ActiveGrid Carriers.ArithmeticCarrier
  Geometry.SmallActiveCharts Cochains.RealCorners Carriers.CarrierVertex Cochains.RealChartCoordinates
  Cochains.RealCornerEvaluation Cochains.RealTargetVertex Homotopy.SignTranslations Spheres.SignControl
  Homotopy.SphericalEndpoint Homotopy.SphericalNormalization Homotopy.SphericalCoherence Homotopy.SphericalHopfData
  Carriers.CarrierRestrictionData2 Carriers.OctonionCarrierCore Geometry.GridBoxes Geometry.GridRegions.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Division.
  Context `{Funext}.
  Local Notation X := (Sphere 0).
  Local Notation F := (@face 16).
  Local Notation P := (@proper_face 16).
  Local Notation w := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation src := (region_member (active_product_region 0)).
  Local Notation tgt := (active_target_region 0).
  Local Notation G := (arithmetic_collage_geometry RealAlgebra).
  Local Notation bound := (algebra_dimension_bound RealAlgebra).
  Local Notation op := (arithmetic_collage_value RealAlgebra).
  Local Notation product_chart := (small_active_product_chart 0 bound X).
  Local Notation target_chart := (small_active_target_chart 0 bound X).
  Local Notation reader := (arithmetic_collage_forward RealAlgebra X).
  Definition collage_corner_certificate b c : certificate F src (real_corner b c) :=
    fun q k => region_closed _ q _ k (real_corner_source b c).
  Definition collage_signed_certificate b c : certificate F (region_member (output_region RealAlgebra (real_corner b c)))
    (real_corner (sign_product b c) true) := fun q k => region_closed _ q _ k (real_signed_output b c).
  Local Notation region_map b c := (cell_image F (face_reflexive 16) F (output_region RealAlgebra)
    (output_image RealAlgebra) (collage_corner_certificate b c)).
  Local Notation target_cert b c := (map_certificate F (region_map b c) (collage_signed_certificate b c)).
  Local Notation iv b c := (carrier_vertex15 P F w rk src X (real_corner b c)
    (real_corner_rank b c) (collage_corner_certificate b c)).
  Local Notation ov b c := (carrier_vertex17 P F w rk (region_member tgt) X (real_corner (sign_product b c) true)
    (real_corner_rank _ _) (target_cert b c)).
  Local Opaque active_product_chart active_target_chart cochain15 cochain17
    shadow_lift15 shadow_lift_equiv15 collage_target15 collage_target_equiv15 collage_shadow15.
  Definition arithmetic_signed_vertex b c (s : region_sections17 P F w rk X tgt) : iv b c (reader s) = ov b c s :=
    collage_read_vertex G X arithmetic_collage_identity (arithmetic_collage_inside RealAlgebra)
      (output_solid RealAlgebra X) src tgt (arithmetic_collage_image RealAlgebra)
      (real_corner b c) (real_corner_rank b c) (collage_corner_certificate b c) (region_map b c)
      (real_corner (sign_product b c) true) (real_corner_rank _ _) (collage_signed_certificate b c) s.

End Division.
Set Printing Universes.
About arithmetic_signed_vertex.
About collage_corner_certificate.
About collage_signed_certificate.
