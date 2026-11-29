(** The intersection comparison on equal outer targets and nested finite boxes. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Cochains.GradedSections Geometry.GridBoxes Cochains.CochainMatching Carriers.CollageBase
  Carriers.JointComparisons3 Carriers.JointBaseSolid Carriers.JointGridSolid Geometry.GridRegions
  Carriers.ArithmeticCollage Carriers.PrincipalGrid Carriers.SwappedPrincipal Geometry.BlockExchange
  Cochains.RestrictionCoherence Algebra.FiniteAlgebra Carriers.ArithmeticCarrier Carriers.UnitWallCarrier.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Seed.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D)
    (B : C -> DecidableRegion (coll_tl G)) (X : Type0) (U : C -> Type0) (V : DecidableRegion (coll_tl G)).
  Local Notation K := (coll_rebox G B).
  Local Notation both := (fun p => (region_member V p * region_member V p)%type).
  Local Notation res := (res10 (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)).
  Local Notation R := (rel10 (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G) both (@paths@{Set} X)).
  Definition joint_same_target (s : collage0 G X U V) (t : collage0 K X U V)
    (same : s.1.1.1.1.1.1.1 = t.1.1.1.1.1.1.1) : joint0 G B X U V V s t.
  Proof.
    pose (l := fun (p:D) (z:both p) => fst z).
    pose (r := fun (p:D) (z:both p) => snd z).
    pose (u := s.1.1.1.1.1.1.1).
    refine (transport (R (res l u))
      (ap (fun k => res k u) (path_predicate_inclusion l r) @ ap (res r) same) _).
    exact (reflexive10 (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G) both (res l u)).
  Defined.
End Seed.
Section Finite.
  Context `{Funext} (a : HopfAlgebra) (side : AxisSide) (X : Type0).
  Local Notation d := (algebra_dimension a).
  Local Notation W := (unit_carrier a side).
  Local Notation src := (@proper_face 16).
  Local Notation U := (unit_axis_regions d side).
  Local Notation G := (arithmetic_collage_geometry a).
  Definition joint_good_arithmetic (p : grid_cell 16) (h : region_member U p) x y :=
    joint_nested_base G W X (face_reflexive 16) (proper_region src p) (output_region a p) (W p)
      (unit_refines a side p) (output_solid10 a X p) x y.
  Local Notation P := (carrier_mark_geometry (principal_axis_mark d side)).
  Definition selected_axis_rank (p : grid_cell 16) :
    cell_dim 16 (select_axis side p) = cell_dim 16 p.
  Proof. destruct side; [exact (block_exchange_rank 8 p)|reflexivity]. Defined.
  Definition joint_good_principal (p : grid_cell 16) (h : region_member U p) x y :=
    joint_nested_base P W X (face_reflexive 16) (proper_region src p)
      (principal_grid_region 16 (select_axis side p)) (W p)
      (selected_unit_faces a side p h)
      (principal_solid10_low X (select_axis side p)
        (transport (fun k => (k < 10)%nat) (selected_axis_rank p)^
          (lt_leq_lt_trans (principal_axis_bound d (algebra_dimension_bound a) side p h)
            (lt_leq_lt_trans (algebra_dimension_bound a) (_ : (7<10)%nat))))) x y.
End Finite.

