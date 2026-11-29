(** Postcomposition on both factors of the actual pinned product chart.
    At the outer wall the parameter type is itself a function space. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres.
From SyntheticHopf Require Import Cochains.GradedSections Geometry.GridBoxes Geometry.GridRegions Geometry.GridBlocks
  Cochains.SectionRestriction Cochains.SectionPost Cochains.RegionCovers Geometry.WallUnions
  Geometry.WallModel Geometry.DoubleWallModel Geometry.WallPost Cochains.TargetPost
  Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.PinnedCarrierCharts Geometry.ActiveGrid
  Geometry.ActiveSouth Geometry.SmallWallInterfaces Geometry.SmallActiveCharts Geometry.ActiveWallFormula Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Double.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rk : C -> nat)
    (ident : forall p, le p p) (X Y L : Type0) (loops : uniform_loops Y L) (f : X -> Y).
  Local Notation Fac := (DisjointRegionPair le).
  Local Notation Reg := (DecidableRegion le).
  Local Notation solid A := (solid_clips@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rk A).
  Local Notation walls := (wall_region le).
  Local Notation post b := (post17 pr le weak rk (region_member b) f).
  Context (l r : list Fac) (b : Reg)
    (bx : solid X l b) (by' : solid Y l b)
    (rx : iterated_facet_intersections le r b (solid X l)) (ry : iterated_facet_intersections le r b (solid Y l)).
  Local Notation box := (walls l b).
  Local Notation P := (wall_sphere l).
  Local Notation first A clips := (small_first_wall_equiv pr le weak rk ident A l b clips).
  Local Notation both A clips rect := (small_second_wall_chart pr le weak rk ident A l b clips
    (first A clips) r rect).1.
  Local Notation lower := (first_chart_post pr le weak rk ident X Y L loops f l b bx by').
  Local Definition compare_charts := small_wall_chart_post pr le weak rk ident X Y f box
    (P -> X) (P -> Y) (P -> L) (loops_of_function_space P loops) (fun t => f o t)
    (first X bx) (first Y by') lower r box (fun _ => idmap).
  Local Definition cx := small_outer_coefficients pr le weak rk ident X l b bx
    (first X bx) r b box (fun _ => idmap) (fun _ => idmap) (fun _ => idmap) rx.
  Local Definition cy := small_outer_coefficients pr le weak rk ident Y l b by'
    (first Y by') r b box (fun _ => idmap) (fun _ => idmap) (fun _ => idmap) ry.
  Local Definition changed := compare_charts cx cy.
  Local Opaque wall_model Geometry.DoubleWallModel.outer_coefficients post17.
  Definition double_chart_post (g : wall_sphere r -> P -> X) :
    post (walls r box) (both X bx rx g) = both Y by' ry (fun y x => f (g y x)).
  Proof.
    unfold second_wall_chart.
    pose proof (changed g) as comparison.
    unfold cx, cy, Geometry.WallPost.post in comparison.
    exact comparison.
  Defined.
End Double.

Section Product.
  Context `{Funext} (d : nat) (bound : (d <= 7)%nat)
    (X Y L : Type0) (loops : uniform_loops Y L) (f : X -> Y).
  Local Notation pr := (@proper_face 16).
  Local Notation F := (@face 16).
  Local Notation weak := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation ident := (face_reflexive 16).
  Local Notation m := (active_input_pattern d).
  Local Notation wl := (pinned_left_facets 8 8 127 m).
  Local Notation wr := (pinned_right_facets 8 8 127 m).
  Local Notation b := (pinned_product_region 8 8 127 m m).
  Local Notation rect A := (active_wall_rectangles d A).
  Local Notation prep A := (active_wall_inner_clips d A).
  Local Notation both A := (active_wall_outer d A).1.
  Local Notation chart A := (small_pinned_product_grid_chart 8 8 127 m m (_ : (16 < 17)%nat)
    d d (active_input_dimension d bound) (active_input_dimension d bound) A).
  Local Opaque post17 first_wall_equiv second_wall_chart
    active_wall_rectangles active_wall_inner_clips pinned_product_grid_chart.
  Local Notation U := (region_member (active_product_region d)).
  Local Definition active_coordinates_post (g : Sphere d * Sphere d -> X) :
    (fun y x => f (active_pair_coordinates d bound X g y x)) =
      active_pair_coordinates d bound Y (f o g).
  Proof.
    apply path_forall. intro y. apply path_forall. intro x.
    exact (ap f (active_pair_coordinates_beta d bound X g x y) @
      (active_pair_coordinates_beta d bound Y (f o g) x y)^).
  Defined.
  Definition active_product_chart_post (g : Sphere d * Sphere d -> X) :
    post17 pr F weak rk U f (chart X g) = chart Y (f o g).
  Proof.
    refine (ap (post17 pr F weak rk U f) (active_product_wall_formula d X bound g) @ _).
    refine (_ @ (active_product_wall_formula d Y bound (f o g))^).
    unfold active_wall_outer, active_wall_inner.
    refine (double_chart_post pr F weak rk ident X Y L loops f wl wr b
      (prep X) (prep Y) (rect X) (rect Y) (active_pair_coordinates d bound X g) @ _).
    exact (ap (both Y) (active_coordinates_post g)).
  Defined.
End Product.
