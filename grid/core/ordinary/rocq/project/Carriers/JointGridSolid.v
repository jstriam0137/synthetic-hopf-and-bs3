From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Cochains.GradedSections Geometry.GridBoxes Cochains.RegionCovers Cochains.SectionRestriction
  Cochains.TerminalField Cochains.SectionHeight Geometry.GridRegions Geometry.GridDimension Geometry.GridBlocks
  Geometry.ActiveGrid Geometry.PinnedDimension Algebra.FiniteAlgebra Carriers.ArithmeticCarrier Carriers.UnitWallCarrier
  Carriers.PrincipalGrid Carriers.JointBaseSolid.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.
Local Notation P := (@proper_face 16).
Local Notation F := (@face 16).
Local Notation w := (grid_weaken 16).
Local Notation rk := (cell_dim 16).
Definition principal_axis_bound d (bound : d <= 7) side p
  (h : region_member (unit_axis_regions d side) p) : rk p <= d.
Proof.
  destruct side.
  - exact (pinned_sphere_dimension 16 127 (active_left_unit_pattern d) d
      (transport (fun k => k <= S d) (active_left_unit_dimension d bound)^ (leq_refl _)) p h).
  - exact (pinned_sphere_dimension 16 127 (active_target_pattern d) d
      (transport (fun k => k <= S d) (active_target_dimension d bound)^ (leq_refl _)) p h).
Defined.
Definition output_rank_below_ten `{Funext} a p q (h : region_member (output_region a p) q) : rk q < 10.
Proof.
  rewrite (block_dimensions 8 8 q).
  pose (u := fst (snd (fst (output_spec a p q) h))).
  pose (right := pattern_grid_dimension 127 8 active_unit_pattern (second_block 8 8 q) u).
  refine (lt_leq_lt_trans (nat_add_monotone (grid_dimension_bound 8 (first_block 8 8 q)) right) _).

Defined.
Definition output_solid10 `{Funext} a X p :
  IsEquiv (@const10 _ P F w rk (region_member (output_region a p)) X) :=
  @isequiv_compose _ _ _ _ (output_solid a X p) _ (equiv_isequiv (truncate10 P F w rk
    (face_reflexive 16) (region_member (output_region a p)) X (output_rank_below_ten a p))).
Definition principal_solid10_low `{Funext} X p (bound : rk p < 10) :
  IsEquiv (@const10 _ P F w rk (region_member (principal_grid_region 16 p)) X) :=
  @isequiv_compose _ _ _ _ (principal_grid_solid X p) _ (equiv_isequiv (truncate10 P F w rk
    (face_reflexive 16) (region_member (principal_grid_region 16 p)) X
      (fun q h => lt_leq_lt_trans (face_dim_mono 16 q p h) bound))).
Definition principal_axis_solid10 `{Funext} d (low : d <= 7) side X p
  (h : region_member (unit_axis_regions d side) p) :
  IsEquiv (@const10 _ P F w rk (region_member (principal_grid_region 16 p)) X) :=
  principal_solid10_low X p (lt_leq_lt_trans (principal_axis_bound d low side p h)
    (lt_leq_lt_trans low (_ : 7 < 10))).
Section Prefix.
  Context `{Funext} (U : grid_cell 16 -> Type0) (X : Type0) (bound : forall p, U p -> rk p <= 7).
  Local Definition vacant k (hi : 7 < k) p (r : rk p = k) (u : certificate F U p) : Empty :=
    lt_irrefl 7 (lt_lt_leq_trans hi (transport (fun h => h <= 7) r (bound p (u p (face_reflexive 16 p))))).
  Definition principal_drop9 : cochain9 P F w rk U X <~> cochain8 P F w rk U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro s.
    refine (vacant_fields (fun p => rk p = 8) (certificate F U) (vacant 8 _) _).
    all: exact _.
  Defined.
  Definition principal_drop10 : cochain10 P F w rk U X <~> cochain9 P F w rk U X.
  Proof.
    refine (@Build_Equiv _ _ pr1 (@isequiv_pr1_contr _ _ _)). intro s.
    refine (vacant_fields (fun p => rk p = 9) (certificate F U) (vacant 9 _) _).
    all: exact _.
  Defined.
  Definition principal_short_axis := principal_drop9 oE principal_drop10.
End Prefix.
Definition axis_short `{Funext} d (low : d <= 7) side X :=
  principal_short_axis (region_member (unit_axis_regions d side)) X
    (fun p h => leq_trans (principal_axis_bound d low side p h) low).

