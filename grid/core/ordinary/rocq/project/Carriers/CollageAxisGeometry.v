From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.GradedSections Geometry.GridRegions Geometry.BlockExchange Geometry.MarkedGrid
  Carriers.UnitWallCarrier Geometry.ActiveGrid Algebra.FiniteAlgebra Carriers.PrincipalGrid Carriers.SwappedPrincipal
  Carriers.SwappedPrincipalEvaluation Carriers.JointGridSolid Carriers.JointBaseSolid Carriers.JointComparisons3
  Carriers.ArithmeticCarrier Carriers.ArithmeticCollage Carriers.CarrierRestrictionData2 Carriers.CollageBase.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Axes.
  Context `{Univalence} (a:HopfAlgebra) (side:AxisSide).
  Local Notation d := (algebra_dimension a).
  Local Notation U := (region_member (unit_axis_regions d side)).
  Local Notation V := (active_target_region d).
  Local Notation K := (unit_carrier a side).
  Local Notation G := (arithmetic_collage_geometry a).
  Local Notation M := (principal_axis_mark d side).
  Local Notation N := (carrier_mark_geometry M).
  Local Notation P := (@proper_face 16).
  Local Notation F := (@face 16).
  Local Notation w := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation pc p := (principal_grid_region 16 (select_axis side p)).
  Definition principal_box_inside q p (h:P q p) : region_inclusion (pc q) (pc p).
  Proof.
    refine (fun t f => principal_grid_trans 16 t (select_axis side q) (select_axis side p) f _).
    destruct side; [exact (block_exchange_face 8 q p (fst h))|exact (fst h)].
  Defined.
  Definition principal_box_image : CarrierImage F (fun p => pc p) U V :=
    fun p h q f => unit_image a side p h q (selected_unit_faces a side p h q f).
End Axes.
Definition finite_axis_principal_path `{Univalence} d side :
  principal_axis_mark d UnitsOnRight = principal_axis_mark d side :=
  match side return principal_axis_mark d UnitsOnRight = principal_axis_mark d side with
  | UnitsOnLeft => swapped_principal_grid d | UnitsOnRight => idpath end.
Definition finite_axis_mark_path `{Univalence} d side :=
  ap (@pr1 _ _) (finite_axis_principal_path d side).
Definition finite_axis_action10 `{Univalence} d side X :=
  marked_action (fun m => marked10 m X) (finite_axis_mark_path d side).
Definition finite_axis_action8 `{Univalence} d side X :=
  equiv_path _ _ (ap (fun m => carrier_mark_co8 m X) (finite_axis_principal_path d side)).
Definition marked_axis_truncation {A B:CarrierMarkedGrid (@face 16)} (p:A=B) (X:Type0)
  (s:marked10 A.1 X) :
  equiv_path _ _ (ap (fun m => carrier_mark_co8 m X) p) s.1.1 =
    (marked_action (fun m => marked10 m X) (ap (@pr1 _ _) p) s).1.1.
Proof. destruct p. reflexivity. Defined.
