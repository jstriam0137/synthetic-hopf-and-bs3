(** The literal two-stage prefix of the actual low-rank finite-product reader,
    after restriction to a unit axis. No native or refinement comparison is
    required for this computation. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Cochains.GradedSections Geometry.GridBoxes
  Cochains.SectionRestriction Cochains.RegionCovers Geometry.GridRegions Geometry.GridBlocks
  Geometry.ActiveGrid Geometry.ActiveUnitInclusions Algebra.FiniteAlgebra Carriers.ArithmeticCarrier
  Carriers.UnitWallCarrier Carriers.LowCarrierProduct Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierEvaluation2 Carriers.CarrierEvaluation3
  Foundations.NormalizedEvaluation3 Cochains.GenericEvaluationPrefix.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.

Section Prefix.
  Context `{Funext} (a : HopfAlgebra) (X : Type0).
  Local Notation d := (algebra_dimension a).
  Local Notation rk := (cell_dim 16).
  Local Notation P := (@proper_face 16).
  Local Notation F := (@face 16).
  Local Notation w := (grid_weaken 16).
  Local Notation idf := (face_reflexive 16).
  Local Notation T := (output_region a).
  Local Notation it := (fun q p (h : proper_face q p) => output_monotone a q p (fst h)).
  Local Notation st := (output_solid a X).
  Local Notation V := (active_target_region d).
  Local Notation source := (region_member (active_product_region d)).
  Local Notation M := (carrier_models3 P F w rk idf P F w rk T it X st).
  Definition finite_model2 := (@center _ M).1.
  Context (side : AxisSide).
  Local Notation U := (region_member (unit_axis_regions d side)).
  Definition unit_axis_into_product : forall p, U p -> source p :=
    match side return forall p, region_member (unit_axis_regions d side) p -> source p with
    | UnitsOnLeft => active_left_into_product d
    | UnitsOnRight => active_right_into_product d
    end.
  Definition restricted_arithmetic_image := restrict_image F T unit_axis_into_product (output_image a).
  Definition finite_axis_program2 := canonical_program2 P F w rk idf F T it U V restricted_arithmetic_image.
  Definition finite_axis_read2 := carrier_read2 P F w rk idf P F w rk T it X st
    finite_model2 U V finite_axis_program2.
  Definition finite_axis_prefix2 (s : region_sections17 P F w rk X V) :
    res2 P F w rk unit_axis_into_product (((arithmetic_reader3 a X).1 s).1) = finite_axis_read2 s :=
    carrier_axis_prefix2 P F w rk idf P F w rk T it X st unit_axis_into_product
      V (output_image a) finite_axis_program2 s.
End Prefix.
