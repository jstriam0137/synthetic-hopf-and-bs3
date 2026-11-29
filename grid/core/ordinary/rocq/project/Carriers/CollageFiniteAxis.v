(** Read both unit axes of the arithmetic product through the same
    finite wall box. The principal branch supplies the native chart values. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Geometry.SmallCollage Cochains.GradedSections Geometry.GridBoxes Carriers.Collage15 Carriers.CollageAxisGeometry
  Carriers.JointGridSolid Carriers.JointGridInputs Carriers.JointChosen8 Carriers.JointEvaluation8 Carriers.JointComparisons3
  Carriers.CarrierAxisChoice Cochains.SourceComparison8 Geometry.ActiveGrid Geometry.GridRegions Algebra.FiniteAlgebra
  Carriers.PrincipalGrid Carriers.SwappedPrincipal Carriers.SwappedPrincipalEvaluation
  Carriers.ArithmeticCarrier Carriers.ArithmeticCollage Carriers.UnitWallCarrier Cochains.UnitAxisPrefix Carriers.CarrierRestrictionData2.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Axis.
  Universe axis_facets.
  Local Notation grid_unit_solid := (unit_solid@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set axis_facets Set Set Set}) (only parsing).
  Local Notation grid_unit_image := (unit_image@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set axis_facets Set}) (only parsing).
  Local Notation grid_unit_carrier := (unit_carrier@{Set Set Set Set Set Set axis_facets Set Set Set}) (only parsing).
  Local Notation grid_principal_grid_solid := (principal_grid_solid@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_principal_axis_mark := (principal_axis_mark@{axis_facets Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_carrier_mark_geometry := (carrier_mark_geometry@{axis_facets Set Set Set}) (only parsing).
  Local Notation grid_principal_box_image := (principal_box_image@{Set axis_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_principal_box_inside := (principal_box_inside@{Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_active_target_region := (active_target_region@{axis_facets Set Set Set}) (only parsing).
  Local Notation grid_unit_axis_regions := (unit_axis_regions@{axis_facets Set Set Set}) (only parsing).
  Local Notation grid_arithmetic_collage_geometry := (arithmetic_collage_geometry@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_arithmetic_collage_inside := (arithmetic_collage_inside@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_restricted_arithmetic_image := (restricted_arithmetic_image@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set axis_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_joint_good_arithmetic := (joint_good_arithmetic@{axis_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_joint_same_target := (joint_same_target@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_joint_good_principal := (joint_good_principal@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set axis_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_principal_native8 := (principal_native8@{Set Set Set Set Set Set Set Set Set Set Set Set axis_facets Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_finite_axis_action8 := (finite_axis_action8@{Set axis_facets Set axis_facets Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_principal_left_readback8 := (principal_left_readback8@{axis_facets Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_principal_right_readback8 := (principal_right_readback8@{Set Set Set Set Set Set Set Set Set Set Set axis_facets Set Set Set Set}) (only parsing).
  Local Notation grid_face := (face@{Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_proper_face := (proper_face@{Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_ordinary_grid_weaken := (grid_weaken@{Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_cell_dim := (cell_dim@{Set Set Set}) (only parsing).
  Local Notation grid_unit_inside := (unit_inside@{Set Set Set Set Set Set Set Set Set axis_facets Set Set Set Set}) (only parsing).
  Local Notation grid_face_reflexive := (face_reflexive@{Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_select_axis := (select_axis@{Set Set Set}) (only parsing).
  Context `{Univalence} (a:HopfAlgebra) (side:AxisSide) (X:Type0).
  Local Notation d := (algebra_dimension a).
  Local Notation V := (grid_active_target_region d).
  Local Notation U := (region_member (grid_unit_axis_regions d side)).
  Local Notation G := (grid_arithmetic_collage_geometry a).
  Local Notation N := (grid_carrier_mark_geometry (grid_principal_axis_mark d side)).
  Local Notation K := (grid_unit_carrier a side).
  Local Notation P := (@grid_proper_face 16).
  Local Notation F := (@grid_face 16).
  Local Notation w := (grid_ordinary_grid_weaken 16).
  Local Notation rk := (grid_cell_dim 16).
  Local Notation idp := (grid_face_reflexive 16).
  Local Notation ib := (fun q p (h:grid_proper_face q p) => grid_unit_inside a side q p (fst h)).
  Local Notation sb := (grid_unit_solid a side X).
  Local Notation img := (grid_unit_image a side).
  Local Notation pn := (grid_principal_box_inside side).
  Local Notation sn := (fun p => grid_principal_grid_solid X (grid_select_axis side p)).
  Local Notation imgN := (grid_principal_box_image a side).
  Context (s:tiny_collage0 G X U V).
  Definition unit_wall_value : tiny_cochain8 P F w rk U X :=
    tiny_carrier_value8 (coll_rebox G K) X idp ib sb U V img s.
  Definition unit_principal_value : tiny_cochain8 P F w rk U X := tiny_carrier_value8 N X idp pn sn U V imgN s.
  Local Opaque carrier_value8 carrier_fill8.
  Definition arithmetic_wall_comparison (v:tiny_cochain8 P F w rk U X) (e:tiny_collage8 G X U V)
    (link:tiny_shadow_lift8 G X U V v=tiny_collage_shadow8 G X U V e)
    (hit:tiny_collage_target8 G X U V e=s) : v=unit_wall_value :=
    compare_with_chosen8 G K X idp (grid_arithmetic_collage_inside a) ib sb U V (grid_restricted_arithmetic_image a side) img
      (grid_joint_good_arithmetic a side X) s (grid_joint_same_target G K X U V s s 1) v e link hit.
  Definition principal_wall_comparison : unit_principal_value=unit_wall_value :=
    compare_with_chosen8 N K X idp pn ib sb U V imgN img (grid_joint_good_principal a side X) s
      (grid_joint_same_target N K X U V s s 1) unit_principal_value (tiny_carrier_fill8 N X sn U V s)
      (tiny_carrier_link8 N X idp pn sn U V imgN s) (tiny_carrier_hit8 N X sn U V s).
  Definition unit_principal_native (v:tiny_cochain8 P F w rk U X) (e:tiny_collage8 N X U V)
    (link:tiny_shadow_lift8 N X U V v=tiny_collage_shadow8 N X U V e) :
    v=grid_finite_axis_action8 d side X (grid_principal_native8 d X (tiny_collage_target8 N X U V e)).
  Proof.
    destruct side.
    - exact (grid_principal_left_readback8 d X v e link).
    - exact (grid_principal_right_readback8 d X v e link).
  Qed.
  Definition finite_axis_carried8 (v:tiny_cochain8 P F w rk U X) (e:tiny_collage8 G X U V)
    (link:tiny_shadow_lift8 G X U V v=tiny_collage_shadow8 G X U V e)
    (hit:tiny_collage_target8 G X U V e=s) :
    v=grid_finite_axis_action8 d side X (grid_principal_native8 d X s) :=
    arithmetic_wall_comparison v e link hit @ principal_wall_comparison^ @
      unit_principal_native unit_principal_value (tiny_carrier_fill8 N X sn U V s) (tiny_carrier_link8 N X idp pn sn U V imgN s) @
      ap (fun z => grid_finite_axis_action8 d side X (grid_principal_native8 d X z)) (tiny_carrier_hit8 N X sn U V s).
End Axis.
