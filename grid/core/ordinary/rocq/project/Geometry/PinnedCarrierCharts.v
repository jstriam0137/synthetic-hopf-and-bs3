(** Uniform sphere/product interfaces for finite carrier data in a
    common ambient mesh. Counting one free axis gives the real case. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.SectionRestriction
  Geometry.GridBoxes Cochains.RegionCovers Geometry.GridRegions Geometry.GridSphereCharts
  Homotopy.GridChartNormalization Geometry.PinnedRectangles Geometry.PinnedCharts
  Geometry.PinnedDimension Cochains.SectionHeight.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Definition pattern_sphere_index n (modes : GridAxisPattern n) d
  (count : pattern_dimension n modes = S d) :
  cube_suspension (pattern_dimension n modes) = Sphere d :=
  ap cube_suspension count @ cube_suspension_sphere d.

Definition pinned_sphere_grid_chart `{Funext} n top modes (bound : n < 17) d
  (count : pattern_dimension n modes = S d) (X : Type0) :
  (Sphere d -> X) <~> region_sections17 (@proper_face n) (@face n) (grid_weaken n)
    (cell_dim n) X (pinned_cube_boundary n top modes) :=
  pinned_cube_chart n top modes bound X oE
    equiv_path _ _ (ap (fun A : Type0 => A -> X) (pattern_sphere_index n modes d count)^).

Definition pinned_sphere_grid_constant `{Funext} n top modes (bound : n < 17) d
  (count : pattern_dimension n modes = S d) (X : Type0) x :
  pinned_sphere_grid_chart n top modes bound d count X (fun _ => x) =
    const17 (@proper_face n) (@face n) (grid_weaken n) (cell_dim n)
      (region_member (pinned_cube_boundary n top modes)) x :=
  ap (pinned_cube_chart n top modes bound X) (arrow_transport_constant _ x)
    @ pinned_cube_chart_constant n top modes bound X x.

Definition pinned_product_grid_chart `{Funext} n m top lmode rmode (bound : n+m < 17) d e
  (left : pattern_dimension n lmode = S d) (right : pattern_dimension m rmode = S e) (X : Type0) :
  (Sphere d * Sphere e -> X) <~> region_sections17 (@proper_face (n+m)) (@face (n+m))
    (grid_weaken (n+m)) (cell_dim (n+m)) X
    (pinned_product_boundary n m top lmode rmode) :=
  pinned_product_chart n m top lmode rmode bound X oE
    equiv_path _ _ (ap011 (fun L R : Type0 => L * R -> X)
      (pattern_sphere_index n lmode d left)^ (pattern_sphere_index m rmode e right)^).

Definition pinned_product_grid_constant `{Funext} n m top lmode rmode (bound : n+m < 17) d e
  (left : pattern_dimension n lmode = S d) (right : pattern_dimension m rmode = S e) (X : Type0) x :
  pinned_product_grid_chart n m top lmode rmode bound d e left right X (fun _ => x) =
    const17 (@proper_face (n+m)) (@face (n+m)) (grid_weaken (n+m)) (cell_dim (n+m))
      (region_member (pinned_product_boundary n m top lmode rmode)) x :=
  ap (pinned_product_chart n m top lmode rmode bound X) (product_arrow_transport_constant _ _ x)
    @ pinned_product_chart_constant n m top lmode rmode bound X x.

Definition pinned_sphere_carrier_chart `{Funext} n top modes (bound : n < 17) d
  (count : pattern_dimension n modes = S d) (height : d < 10) (X : Type0) :
  (Sphere d -> X) <~> cochain10 (@proper_face n) (@face n) (grid_weaken n) (cell_dim n)
    (region_member (pinned_cube_boundary n top modes)) X :=
  truncate10 (@proper_face n) (@face n) (grid_weaken n) (cell_dim n)
    (face_reflexive n) (region_member (pinned_cube_boundary n top modes)) X
    (fun p h => lt_leq_lt_trans
      (pinned_sphere_dimension n top modes d (transport (fun k => k <= S d) count^ (leq_refl _)) p h) height)
    oE pinned_sphere_grid_chart n top modes bound d count X.

Definition pinned_product_carrier_chart `{Funext} n m top lmode rmode (bound : n+m < 17) d e
  (left : pattern_dimension n lmode = S d) (right : pattern_dimension m rmode = S e)
  (height : d+e < 15) (X : Type0) :
  (Sphere d * Sphere e -> X) <~> cochain15 (@proper_face (n+m)) (@face (n+m))
    (grid_weaken (n+m)) (cell_dim (n+m))
    (region_member (pinned_product_boundary n m top lmode rmode)) X :=
  truncate15 (@proper_face (n+m)) (@face (n+m)) (grid_weaken (n+m)) (cell_dim (n+m))
    (face_reflexive (n+m)) (region_member (pinned_product_boundary n m top lmode rmode)) X
    (fun p h => lt_leq_lt_trans (pinned_product_dimension n m top lmode rmode d e
      (transport (fun k => k <= S d) left^ (leq_refl _))
      (transport (fun k => k <= S e) right^ (leq_refl _)) p h) height)
    oE pinned_product_grid_chart n m top lmode rmode bound d e left right X.

