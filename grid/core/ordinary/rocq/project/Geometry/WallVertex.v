(** At either side of a wall, evaluating the existing chart at a vertex
    samples its coefficient room at the corresponding suspension pole. *)
From HoTT Require Import Basics Types Spaces.List.Core Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.Regions Cochains.RegionCovers Geometry.WallUnions Geometry.WallComparison
  Geometry.WallModel Geometry.WallPoles Carriers.CarrierVertex Cochains.VertexRestriction.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Walls.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat) (ident : forall p, le p p)
    (X : Type0) (ambient : DecidableRegion le) (P : Type0)
    (rho : P -> (region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X ambient : Type0))
    (f : DisjointRegionPair le) (rest : list (DisjointRegionPair le))
    (b : DecidableRegion le) (i : region_inclusion b ambient)
    (h : iterated_facet_intersections@{_ Set Set} le (cons f rest) b (CoefficientChartData@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X ambient P rho)).
  Local Notation fs := (cons f rest).
  Local Notation walls := (wall_region@{_} le fs b).
  Local Notation cover := (negative_cover@{_} le rest b f).
  Local Notation chart := (wall_model@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident X ambient P rho fs b i h).1.
  Context (p : C) (r : rank p = 0%nat).
  Local Notation cert U := (certificate le (region_member U) p).
  Local Notation sample U := (carrier_vertex17 pr le weak rank (region_member U) X p r).
  Local Definition cert_of (U : DecidableRegion le) (a : region_member U p) : cert U :=
    fun q k => region_closed U q p k a.
  Local Definition cert_change (U : DecidableRegion le) (u v : cert U) s :
    sample U u s = sample U v s := ap (fun z => sample U z s) (path_ishprop _ _).

  Context (u : cert walls) (v : cert ambient).
  Local Notation restriction := (vertex17_restricted pr le weak rank X).
  Local Notation ref := (wall_reference@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _} pr le weak rank X ambient P rho fs b i).
  Local Notation res := (restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank X).
  Local Opaque wall_model res17 cochain17.
  Local Definition south_restriction (g : wall_sphere@{_} fs -> P) :
    res (cover_ru cover) (chart g) = res (cover_ru cover) (ref (g South)) :=
    wall_south@{_ _} pr le weak rank ident X ambient P rho f rest b i h g.
  Local Definition north_restriction (g : wall_sphere@{_} fs -> P) :
    res (cover_lu cover) (chart g) = res (cover_lu cover) (ref (g North)) :=
    wall_north@{_ _} pr le weak rank ident X ambient P rho f rest b i h g.
  Definition wall_vertex_south (on : region_member (facet_negative_region le f) p)
    (g : wall_sphere@{_} fs -> P) : sample walls u (chart g) = sample ambient v (rho (g South)).
  Proof.
    pose (w := cert_of (cover_right cover) (fst (u p (ident p)),on)).
    refine (cert_change walls u (map_certificate le (cover_ru cover) w) (chart g) @ _).
    refine ((restriction (cover_ru cover) p r w (chart g))^ @ _).
    refine (ap (sample (cover_right cover) w) (south_restriction g) @ _).
    refine (restriction (cover_ru cover) p r w (ref (g South)) @ _).
    refine (restriction (fun q (a : region_member walls q) => i q (fst a)) p r
      (map_certificate le (cover_ru cover) w) (rho (g South)) @ _).
    exact (cert_change ambient
      (map_certificate le (fun q (s : region_member walls q) => i q (fst s))
        (map_certificate le (cover_ru cover) w)) v (rho (g South))).
  Defined.

  Definition wall_vertex_north (on : region_member (facet_positive_region le f) p)
    (g : wall_sphere@{_} fs -> P) : sample walls u (chart g) = sample ambient v (rho (g North)).
  Proof.
    pose (w := cert_of (cover_left cover) (fst (u p (ident p)), union_mark@{Set} le p (inr on))).
    refine (cert_change walls u (map_certificate le (cover_lu cover) w) (chart g) @ _).
    refine ((restriction (cover_lu cover) p r w (chart g))^ @ _).
    refine (ap (sample (cover_left cover) w) (north_restriction g) @ _).
    refine (restriction (cover_lu cover) p r w (ref (g North)) @ _).
    refine (restriction (fun q (a : region_member walls q) => i q (fst a)) p r
      (map_certificate le (cover_lu cover) w) (rho (g North)) @ _).
    exact (cert_change ambient
      (map_certificate le (fun q (s : region_member walls q) => i q (fst s))
        (map_certificate le (cover_lu cover) w)) v (rho (g North))).
  Defined.
End Walls.

