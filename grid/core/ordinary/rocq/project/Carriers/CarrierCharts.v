(** The carrier backend and the ordinary sphere charts use the same
    relevant cochains. Only genuinely vacant dimensions are removed. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.Spheres.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore
  Geometry.GridBoxes Cochains.RegionCovers Geometry.GridRegions Geometry.GridSphereCharts
  Geometry.GridProductCharts Geometry.GridDimension Cochains.SectionHeight.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Set Universe Minimization ToSet.

Definition sphere_backend_bound n (bound : n < 10) : S n < 17.
Proof. exact (lt_lt_leq_trans (leq_succ bound) _). Defined.

Definition product_backend_bound n m (bound : n+m < 15) : (S n)+(S m) < 17.
Proof.
  change (S (n + S m) < 17).
  rewrite nat_add_succ_r.
  exact (leq_succ (leq_succ bound)).
Defined.

Definition sphere_carrier_chart `{Funext} n top (bound : n < 10) (X : Type0)
  : (Sphere n -> X) <~>
    cochain10 (@proper_face (S n)) (@face (S n)) (grid_weaken (S n))
      (cell_dim (S n)) (region_member (cube_boundary (S n) top)) X :=
  truncate10 (@proper_face (S n)) (@face (S n)) (grid_weaken (S n))
    (cell_dim (S n)) (face_reflexive (S n))
    (region_member (cube_boundary (S n) top)) X
    (fun p h => lt_leq_lt_trans (sphere_grid_dimension n top p h) bound)
  oE sphere_grid_chart n top (sphere_backend_bound n bound) X.

Definition product_carrier_chart `{Funext} n m top (bound : n+m < 15) (X : Type0)
  : (Sphere n * Sphere m -> X) <~>
    cochain15 (@proper_face ((S n)+(S m))) (@face ((S n)+(S m)))
      (grid_weaken ((S n)+(S m))) (cell_dim ((S n)+(S m)))
      (region_member (product_boundary_region (S n) (S m) top)) X :=
  truncate15 (@proper_face ((S n)+(S m))) (@face ((S n)+(S m)))
    (grid_weaken ((S n)+(S m))) (cell_dim ((S n)+(S m)))
    (face_reflexive ((S n)+(S m)))
    (region_member (product_boundary_region (S n) (S m) top)) X
    (fun p h => lt_leq_lt_trans (product_grid_dimension n m top p h) bound)
  oE sphere_product_chart n m top (product_backend_bound n m bound) X.

