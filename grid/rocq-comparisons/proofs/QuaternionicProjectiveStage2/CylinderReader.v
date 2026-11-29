(** Reading the actual signed interpolation domain into the original
    quaternionic target.  Full sections through level seventeen are
    reconstructed using the proved intrinsic dimension bound. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.GridBoxes Geometry.GridRegions Geometry.ActiveGrid Geometry.SmallActiveCharts
  Cochains.RegionCovers Cochains.SectionHeight Cochains.GradedSections
  Carriers.CollageBase Carriers.CollageValue15 Carriers.CarrierRestrictionData2
  Carriers.OctonionCarrierCore.
From QuaternionicProjectiveStage2 Require Import PolynomialCarrier CylinderRegion.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section CylinderReader.
  Context `{Funext} (polynomial : grid_vector nat 17 -> quaternion integer_ring).

  Definition cylinder_reader_geometry : CollageGeometry (grid_cell 17) (grid_cell 16) :=
    {| coll_pr := @proper_face 17; coll_le := @face 17;
       coll_weak := grid_weaken 17; coll_rank := cell_dim 17;
       coll_tf := @proper_face 16; coll_tl := @face 16;
       coll_tw := grid_weaken 16; coll_dim := cell_dim 16;
       coll_target := polynomial_output_region 17 polynomial |}.

  Definition cylinder_reader_inside q p (h : @proper_face 17 q p)
    : region_inclusion (polynomial_output_region 17 polynomial q)
        (polynomial_output_region 17 polynomial p)
    := polynomial_output_monotone 17 polynomial q p (fst h).

  Definition cylinder_reader_image : CarrierImage (@face 16)
    (polynomial_output_region 17 polynomial)
    (region_member (cylinder_safe_region polynomial)) (active_target_region 3)
    := fun p h => polynomial_output_image 17 polynomial p (snd h).

  Definition cylinder_reader15 (X : Type0) :=
    collage_value15 cylinder_reader_geometry X (face_reflexive 17)
      cylinder_reader_inside (polynomial_output_solid 17 polynomial X)
      (region_member (cylinder_safe_region polynomial)) (active_target_region 3)
      cylinder_reader_image.

  Definition cylinder_reader17 (X : Type0)
    (s : region_sections17 (@proper_face 16) (@face 16)
      (grid_weaken 16) (cell_dim 16) X (active_target_region 3))
    : region_sections17 (@proper_face 17) (@face 17)
      (grid_weaken 17) (cell_dim 17) X (cylinder_safe_region polynomial)
    := (truncate15 (@proper_face 17) (@face 17) (grid_weaken 17)
        (cell_dim 17) (face_reflexive 17) (region_member (cylinder_safe_region polynomial))
        X (fun p h => lt_leq_lt_trans (cylinder_safe_dimension polynomial p h)
          (_ : 13 < 15)))^-1 (cylinder_reader15 X s).

  Definition cylinder_sphere_reader (X : Type0) (f : Sphere 3 -> X)
    := cylinder_reader17 X (small_active_target_chart 3 (_ : 3 <= 7) X f).
End CylinderReader.

Print Assumptions cylinder_sphere_reader.
