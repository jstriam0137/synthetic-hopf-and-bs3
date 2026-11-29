From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Geometry.GridBoxes Cochains.GradedSections Cochains.SectionRestriction Cochains.RegionCovers
  Cochains.BoxSections Geometry.GridDimension Geometry.GridRegions Carriers.PrincipalDiagonal1 Carriers.CollageCanonical3.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.
Definition principal_grid_hprop n (a b : grid_cell n) : IsHProp (face a b) :=
  in_box_hprop n a (cell_span n b).
Definition principal_grid_decision n (a b : grid_cell n) : Decidable (face a b) :=
  decidable_in_box n a (cell_span n b).
Definition principal_grid_trans n (a b c : grid_cell n) : face a b -> face b c -> face a c :=
  box_downward n a b (cell_span n c).
Definition principal_grid_region n := native_principal (@face n)
  (principal_grid_hprop n) (principal_grid_decision n) (principal_grid_trans n).
Definition principal_grid_geometry n := collage_native_geometry (@proper_face n) (@face n)
  (grid_weaken n) (cell_dim n) (principal_grid_region n).
Definition principal_grid_monotone n (q p : grid_cell n) (w : proper_face q p) :
  region_inclusion (principal_grid_region n q) (principal_grid_region n p) :=
  fun b f => principal_grid_trans n b q p f (fst w).
Definition principal_grid_solid `{Funext} (X : Type0) (p : grid_cell 16) :
  IsEquiv (@const17 _ (@proper_face 16) (@face 16) (grid_weaken 16) (cell_dim 16)
    (region_member (principal_grid_region 16 p)) X) :=
  cell_constant_equiv 16 p X (leq_succ (grid_dimension_bound 16 p)).
