(** The interpolation cylinder has four sphere-boundary blocks and one
    interval coordinate.  Although its ambient grid has seventeen
    coordinates, its cells have dimension at most thirteen.  Intersecting
    with the signed polynomial region gives a genuine down-closed domain. *)
From HoTT Require Import Basics Types Spaces.Nat.Core.
From SyntheticHopf Require Import Algebra.CoordinateScalars Algebra.OctonionNorm
  Geometry.GridBoxes Geometry.GridBlocks Geometry.GridRegions Geometry.GridSphereCharts
  Geometry.GridDimension Geometry.WallUnions Cochains.RegionCovers.
From QuaternionicProjectiveStage2 Require Import PolynomialCarrier.
Unset Allow StrictProp.
Local Open Scope nat_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Definition cylinder_x {A : Type0} (p : grid_vector A 17) := first_block 4 13 p.
Definition cylinder_y {A : Type0} (p : grid_vector A 17) :=
  first_block 4 9 (second_block 4 13 p).
Definition cylinder_z {A : Type0} (p : grid_vector A 17) :=
  first_block 4 5 (second_block 4 9 (second_block 4 13 p)).
Definition cylinder_u {A : Type0} (p : grid_vector A 17) :=
  first_block 4 1 (second_block 4 5 (second_block 4 9 (second_block 4 13 p))).
Definition cylinder_t {A : Type0} (p : grid_vector A 17) :=
  second_block 4 1 (second_block 4 5 (second_block 4 9 (second_block 4 13 p))).

Definition cylinder_x_face p q (h : @face 17 p q)
  : face (cylinder_x p) (cylinder_x q) := first_block_face 4 13 p q h.
Definition cylinder_y_face p q (h : @face 17 p q)
  : face (cylinder_y p) (cylinder_y q)
  := first_block_face 4 9 _ _ (second_block_face 4 13 p q h).
Definition cylinder_z_face p q (h : @face 17 p q)
  : face (cylinder_z p) (cylinder_z q)
  := first_block_face 4 5 _ _ (second_block_face 4 9 _ _ (second_block_face 4 13 p q h)).
Definition cylinder_u_face p q (h : @face 17 p q)
  : face (cylinder_u p) (cylinder_u q)
  := first_block_face 4 1 _ _
      (second_block_face 4 5 _ _ (second_block_face 4 9 _ _ (second_block_face 4 13 p q h))).
Definition cylinder_t_face p q (h : @face 17 p q)
  : face (cylinder_t p) (cylinder_t q)
  := second_block_face 4 1 _ _
      (second_block_face 4 5 _ _ (second_block_face 4 9 _ _ (second_block_face 4 13 p q h))).

Definition cylinder_region_preimage {C D : Type0}
  (F : C -> C -> Type0) (G : D -> D -> Type0)
  (a : C -> D) (fa : forall p q, F p q -> G (a p) (a q))
  (V : DecidableRegion G) : DecidableRegion F.
Proof.
  refine (@Build_DecidableRegion C F (fun p => region_member V (a p)) _ _ _).
  - intro p. exact (region_decision V (a p)).
  - intros p q h v. exact (region_closed V (a p) (a q) (fa p q h) v).
Defined.

Definition cylinder_boundary_region (top time : nat) : DecidableRegion (@face 17) :=
  intersect_regions (@face 17)
    (cylinder_region_preimage (@face 17) (@face 4) cylinder_x cylinder_x_face
      (cube_boundary 4 top))
  (intersect_regions (@face 17)
    (cylinder_region_preimage (@face 17) (@face 4) cylinder_y cylinder_y_face
      (cube_boundary 4 top))
  (intersect_regions (@face 17)
    (cylinder_region_preimage (@face 17) (@face 4) cylinder_z cylinder_z_face
      (cube_boundary 4 top))
  (intersect_regions (@face 17)
    (cylinder_region_preimage (@face 17) (@face 4) cylinder_u cylinder_u_face
      (cube_boundary 4 top))
    (cylinder_region_preimage (@face 17) (@face 1) cylinder_t cylinder_t_face
      (grid_box_region 1 ((0,time),tt)))))).

Definition cylinder_boundary_dimension top time p
  (h : region_member (cylinder_boundary_region top time) p)
  : cell_dim 17 p <= 13.
Proof.
  destruct h as [x [y [z [u t]]]].
  rewrite (block_dimensions 4 13 p),
    (block_dimensions 4 9 (second_block 4 13 p)),
    (block_dimensions 4 5 (second_block 4 9 (second_block 4 13 p))),
    (block_dimensions 4 1 (second_block 4 5 (second_block 4 9 (second_block 4 13 p)))).
  apply (nat_add_monotone (m:=3) (m':=10)); [exact (sphere_grid_dimension 3 top _ x)|].
  apply (nat_add_monotone (m:=3) (m':=7)); [exact (sphere_grid_dimension 3 top _ y)|].
  apply (nat_add_monotone (m:=3) (m':=4)); [exact (sphere_grid_dimension 3 top _ z)|].
  apply (nat_add_monotone (m:=3) (m':=1)).
  - exact (sphere_grid_dimension 3 top _ u).
  - exact (grid_dimension_bound 1 _).
Defined.

Definition cylinder_safe_region `{Funext}
  (polynomial : grid_vector nat 17 -> quaternion integer_ring)
  : DecidableRegion (@face 17) :=
  intersect_regions (@face 17) (cylinder_boundary_region 2047 1024)
    (polynomial_safe_region 17 polynomial).

Definition cylinder_safe_dimension `{Funext} polynomial p
  (h : region_member (cylinder_safe_region polynomial) p)
  : cell_dim 17 p <= 13 := cylinder_boundary_dimension 2047 1024 p (fst h).

Print Assumptions cylinder_safe_region.
Print Assumptions cylinder_safe_dimension.
