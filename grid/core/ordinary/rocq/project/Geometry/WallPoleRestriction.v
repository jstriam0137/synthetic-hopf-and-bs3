(** Pull the pole equation of the existing wall model back along any
    inclusion into the chosen facet. *)
From HoTT Require Import Basics Types Spaces.List.Core Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.RegionCovers Cochains.RestrictionCoherence
  Cochains.RestrictAlong Cochains.RestrictPolePath Geometry.WallUnions Geometry.WallComparison
  Cochains.SectionRestriction Geometry.WallModel Geometry.WallPoles.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section PullPole.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (X : Type0).
  Local Notation Reg := (DecidableRegion le).
  Local Notation sec U := (region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X U : Type0).
  Local Notation res := (restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X).
  Context (ambient : Reg) (P : Type0) (rho : P -> sec ambient)
    (f : DisjointRegionPair le) (rest : list (DisjointRegionPair le)).
  Local Notation fs := (cons f rest).
  Context (b : Reg) (i : region_inclusion b ambient)
    (h : iterated_facet_intersections@{_ Set Set} le fs b (CoefficientChartData@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X ambient P rho)).
  Local Notation W := (negative_cover@{_} le rest b f).
  Local Notation chart := (wall_model@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident X ambient P rho fs b i h).1.
  Local Definition projection : region_inclusion (wall_region@{_} le fs b) ambient :=
    fun p t => i p (fst t).
  Local Definition reference := wall_reference@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _} pr le weak rank X ambient P rho fs b i.
  Context (v : Reg) (inside : region_inclusion v (cover_right W))
    (whole : region_inclusion v (wall_region@{_} le fs b)) (base : region_inclusion v ambient).
  Local Opaque wall_model res17 cochain17.
  Local Definition pole (g : wall_sphere@{_} fs -> P) :
    res (cover_ru W) (chart g) = res (cover_ru W) (reference (g South)) :=
    wall_south@{_ _} pr le weak rank ident X ambient P rho f rest b i h g.
  Definition wall_south_pull (g : wall_sphere@{_} fs -> P) :
    res whole (chart g) = res base (rho (g South)).
  Proof.
    refine (restrict_pole_path@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X (cover_ru W) (cover_ru W) inside
      whole whole (chart g) (reference (g South)) (pole g) @ _).
    exact (restrict_along@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X whole projection base (rho (g South))).
  Defined.
End PullPole.
