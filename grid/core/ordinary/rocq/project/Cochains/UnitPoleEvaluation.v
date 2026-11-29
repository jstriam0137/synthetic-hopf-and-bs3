(** Restricting the outer wall chart to a region inside its high face
    evaluates the outer function at South. This includes a single wall,
    whose equator is empty. *)
From HoTT Require Import Basics Types Spaces.List.Core Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.RegionCovers Geometry.WallPoleRestriction Cochains.SectionRestriction
  Geometry.WallUnions Geometry.WallComparison Geometry.WallModel Geometry.WallPoles Geometry.DoubleWallModel.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Product.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (X : Type0).
  Local Notation Reg := (DecidableRegion le).
  Local Notation Fac := (DisjointRegionPair le).
  Local Notation sec U := (region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X U : Type0).
  Local Notation res := (restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X).
  Context (left : list Fac) (base : Reg).
  Local Notation ready := (solid_clips@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X left).
  Local Notation inner := (wall_region@{_} le left base).
  Context (prep : ready base) (rho : (wall_sphere@{_} left -> X) <~> sec inner)
    (f : Fac) (rest : list Fac).
  Local Notation right := (cons f rest).
  Context (rectangles : iterated_facet_intersections@{_ Set Set} le right base ready).
  Local Notation both := (second_wall_chart@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident X left base prep rho
    right rectangles).1.
  Context (v : Reg) (inside : region_inclusion v (intersect_regions le inner (facet_negative_region le f)))
    (whole : region_inclusion v (wall_region@{_} le right inner)) (core : region_inclusion v inner).
  Local Opaque wall_model res17 cochain17.
  Definition product_south_slice (g : wall_sphere@{_} right -> wall_sphere@{_} left -> X) :
    res whole (both g) = res core (rho (g South)).
  Proof.
    exact (wall_south_pull@{_ _} pr le weak rank ident X inner _ rho f rest inner
      (fun _ => idmap) (Geometry.DoubleWallModel.outer_coefficients@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident X left base prep rho right base inner (fun _ => idmap) (fun _ => idmap) (fun _ => idmap) rectangles) v inside whole core g).
  Defined.
End Product.

