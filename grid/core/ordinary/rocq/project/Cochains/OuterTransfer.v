(** Restrict the outer wall chart with function coefficients to a first
    wall chart whose coefficients are points. The required lower
    equation is the evaluation of the inner chart on the chosen slice. *)
From HoTT Require Import Basics Types Spaces.List.Core.
From SyntheticHopf Require Import Geometry.SmallWallInterfaces Cochains.RegionCovers Cochains.SectionRestriction Geometry.WallUnions
  Geometry.WallComparison Geometry.WallModel Geometry.WallTransfer Geometry.DoubleWallModel Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Outer.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rk : C -> nat)
    (ident : forall p, le p p) (X : Type0).
  Local Notation Fac := (DisjointRegionPair le).
  Local Notation Reg := (DecidableRegion le).
  Local Notation sec b := (region_sections17 pr le weak rk X b : Type0).
  Local Notation res := (restrict_region_sections17 pr le weak rk X).
  Local Notation solid := (solid_clips@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rk X).
  Local Notation walls := (wall_region le).
  Local Notation ct b := (@const17 C pr le weak rk (region_member b) X).
  Context (l r : list Fac) (b : Reg) (bl : solid l b)
    (rho : (wall_sphere l -> X) <~> sec (walls l b))
    (rect : iterated_facet_intersections le r b (solid l)).
  Local Notation box := (walls l b).
  Local Notation chart := (small_second_wall_chart pr le weak rk ident X l b bl rho r rect).1.
  Context (small : Reg) (inc : region_inclusion small box)
    (good : solid r small) (point : wall_sphere l)
    (beta : forall t, res inc (rho t) = ct small (t point))
    (L : Type0) (loops : uniform_loops X L).
  Local Notation target := (small_first_wall_equiv pr le weak rk ident X r small good).
  Local Opaque res17 cochain17 const17 wall_model restrict_region_sections17.
  Local Definition compare_charts := small_wall_chart_restriction pr le weak rk ident X
    box small inc (wall_sphere l -> X) X L loops (fun t => t point)
    rho (ct small) beta r box small (fun _ => idmap) (fun _ => idmap) inc.
  Local Definition large_clips := small_outer_coefficients pr le weak rk ident X
    l b bl rho r b box (fun _ => idmap) (fun _ => idmap) (fun _ => idmap) rect.
  Local Definition small_clips := small_first_ready pr le weak rk X r small good.
  Local Definition on_sections := compare_charts large_clips small_clips.
  Local Opaque Geometry.DoubleWallModel.outer_coefficients Geometry.DoubleWallModel.first_ready.
  Definition product_inner_slice (g : wall_sphere r -> wall_sphere l -> X) :
    res (intersect_region_inclusion le inc (wall_support le r)) (chart g) =
      target (fun y => g y point).
  Proof.
    unfold second_wall_chart, first_wall_equiv, first_wall_chart.
    pose proof (on_sections g) as comparison.
    unfold large_clips, small_clips, Geometry.WallTransfer.res in comparison.
    exact comparison.
  Defined.
End Outer.
