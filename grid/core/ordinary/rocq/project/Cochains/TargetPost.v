(** Naturality of the actual target chart in its coefficient type.
    Postcomposing its identity section gives an equivalence onto
    the target carrier's cochains for every uniform-loop probe. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres.
From SyntheticHopf Require Import Geometry.SmallActiveCharts Geometry.SmallWallInterfaces Cochains.GradedSections Geometry.GridBoxes Geometry.GridRegions
  Cochains.RegionCovers Cochains.SectionPost Cochains.SectionRestriction Geometry.WallPost
  Geometry.WallUnions Geometry.WallModel Geometry.DoubleWallModel Geometry.PinnedCharts
  Geometry.PinnedCarrierCharts Geometry.ActiveGrid Geometry.PinnedRectangles Geometry.ActiveChartHeight
  Cochains.PostHeight Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Coefficients.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rk : C -> nat)
    (ident : forall p, le p p) (X Y L : Type0) (loops : uniform_loops Y L) (f : X -> Y).
  Local Notation ct A b := (@const17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rk (region_member b) A).
  Local Notation post b := (post17 pr le weak rk (region_member b) f).
  Context (fs : list (DisjointRegionPair le)) (base : DecidableRegion le)
    (hx : (solid_clips@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rk X fs base : Type0))
    (hy : (solid_clips@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rk Y fs base : Type0)).
  Local Notation first A := (small_first_wall_equiv pr le weak rk ident A fs base).
  Local Opaque cochain17 post17 const17 wall_model.
  Local Definition on_constants :
    forall x, post base (ct X base x) = ct Y base (f x) :=
    post_constant17 pr le weak rk (region_member base) f.
  Local Definition compare_charts := small_wall_chart_post pr le weak rk ident X Y f
    base X Y L loops f (ct X base) (ct Y base) on_constants fs base (fun _ => idmap).
  Local Definition first_x := small_first_ready pr le weak rk X fs base hx.
  Local Definition first_y := small_first_ready pr le weak rk Y fs base hy.
  Local Definition changed := compare_charts first_x first_y.
  Local Opaque Geometry.DoubleWallModel.first_ready.
  Definition first_chart_post (g : wall_sphere fs -> X) :
    post (wall_region le fs base) (first X hx g) = first Y hy (f o g).
  Proof.
    unfold first_wall_equiv, first_wall_chart.
    pose proof (changed g) as comparison.
    unfold first_x, first_y, Geometry.WallPost.post in comparison.
    exact comparison.
  Defined.
End Coefficients.

Local Definition coefficient_arrow_path {A B X Y : Type0} (p : A = B) (f : X -> Y) (g : A -> X) :
  f o (equiv_path _ _ (ap (fun T : Type0 => T -> X) p) g) =
    equiv_path _ _ (ap (fun T : Type0 => T -> Y) p) (f o g).
Proof. destruct p. reflexivity. Defined.

Section Target.
  Context `{Funext} (d : nat) (bound : (d <= 7)%nat)
    (X Y L : Type0) (loops : uniform_loops Y L) (f : X -> Y).
  Local Notation pr := (@proper_face 16).
  Local Notation le := (@face 16).
  Local Notation weak := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation m := (active_target_pattern d).
  Local Notation fs := (pinned_cube_facets 16 127 m).
  Local Notation base := (pinned_cube_region 16 127 m).
  Local Notation prep A := (small_pinned_cube_rectangles 16 127 m (_ : (16 < 17)%nat) A).
  Local Notation model A := (small_first_wall_equiv pr le weak rk (face_reflexive 16) A fs base (prep A)).
  Local Notation U := (region_member (active_target_region d)).
  Local Notation p := (pattern_sphere_index 16 m d (active_target_dimension d bound))^.
  Local Notation q := (pattern_sphere le 127 16 m idmap (fun _ _ h => h))^.
  Local Notation domain A u g := (equiv_path _ _ (ap (fun T : Type0 => T -> A) u) g).
  Local Opaque cochain17 wall_model first_wall_equiv.
  Definition active_target_chart_post (g : Sphere d -> X) :
    post17 pr le weak rk U f (small_active_target_chart d bound X g)
      = small_active_target_chart d bound Y (f o g).
  Proof.
    refine (first_chart_post pr le weak rk (face_reflexive 16) X Y L loops f
      fs base (prep X) (prep Y) (domain X q (domain X p g)) @ _).
    refine (ap (model Y) _).
    exact (coefficient_arrow_path q f (domain X p g) @
      ap (fun t => domain Y q t) (coefficient_arrow_path p f g)).
  Defined.
End Target.

Section Identity.
  Context `{Funext} (d : nat) (bound : (d <= 7)%nat) (Y L : Type0) (loops : uniform_loops Y L).
  Local Notation pr := (@proper_face 16).
  Local Notation le := (@face 16).
  Local Notation weak := (grid_weaken 16).
  Local Notation rk := (cell_dim 16).
  Local Notation U := (region_member (active_target_region d)).
  Definition active_target_section := small_active_target_carrier_chart d bound (Sphere d) idmap.
  Local Opaque post10 post17 active_target_chart active_target_carrier_chart.
  Definition active_target_post_universal :
    IsEquiv (fun f : Sphere d -> Y => post10 pr le weak rk U f active_target_section).
  Proof.
    refine (isequiv_homotopic (small_active_target_carrier_chart d bound Y) _).
    intro f.
    refine (active_target_height d bound Y f @ _).
    refine ((coefficient_equality10 pr le weak rk U (Sphere d) Y f
      (small_active_target_chart d bound (Sphere d) idmap)
      (small_active_target_chart d bound Y f)
      (active_target_chart_post d bound (Sphere d) Y L loops f idmap))^ @ _).
    exact (ap (post10 pr le weak rk U f) (active_target_height d bound (Sphere d) idmap)^).
  Defined.
End Identity.

