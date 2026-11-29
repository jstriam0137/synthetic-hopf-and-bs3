(** Actual scalar product and target charts evaluated at certified corners.
    Both signs are treated by the pole equations of the selected wall chart. *)
From HoTT Require Import Basics Types Spaces.Nat.Core Spaces.List.Core Spaces.Spheres Homotopy.Suspension.
From SyntheticHopf Require Import Geometry.SmallActiveCharts Geometry.SmallWallCharts Cochains.GradedSections Cochains.SectionRestriction Cochains.RegionCovers
  Geometry.WallUnions Geometry.WallComparison Geometry.WallModel Geometry.DoubleWallModel
  Carriers.CarrierVertex Cochains.VertexHeight Geometry.ActiveChartHeight Geometry.WallVertex Cochains.RealChartCoordinates
  Geometry.GridBoxes Geometry.GridRegions Geometry.GridBlocks Geometry.PinnedRectangles Geometry.PinnedCharts Geometry.PinnedCarrierCharts
  Geometry.ActiveGrid Geometry.ActiveSouth Cochains.RealCorners Cochains.RealChartFaces.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Sample.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rk : C -> nat) (ident : forall p, le p p)
    (X : Type0).
  Local Notation Reg := (DecidableRegion le).
  Local Notation Fac := (DisjointRegionPair le).
  Local Notation sec U := (region_sections17 pr le weak rk X U : Type0).
  Local Notation sample U p e := (carrier_vertex17 pr le weak rk (region_member U) X p e).
  Local Notation ct U := (@const17 C pr le weak rk (region_member U) X).
  Local Notation cert U p := (certificate le (region_member U) p).
  Local Notation walls := (wall_region le).
  Local Notation side f s := (if s then facet_negative_region le f else facet_positive_region le f).
  Local Notation solid := (solid_clips@{_ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rk X).
  Local Notation first f base h := (small_first_wall_equiv pr le weak rk ident X (cons f nil) base h).
  Local Opaque wall_model cochain17.

  Local Definition single_wall_sample (A : Reg) (P : Type0) (rho : P -> sec A)
    (f : Fac) (b : Reg) (incl : region_inclusion b A)
    (h : iterated_facet_intersections le (cons f nil) b (CoefficientChartData pr le weak rk X A P rho))
    p (e : rk p = 0%nat) (u : cert (walls (cons f nil) b) p) (v : cert A p)
    (s : Bool) (on : region_member (side f s) p) (g : Sphere 0 -> P) :
    sample (walls (cons f nil) b) p e u
      ((wall_model pr le weak rk ident X A P rho (cons f nil) b incl h).1 g)
      = sample A p e v (rho (g (real_chart_pole s))).
  Proof.
    destruct s.
    - exact (wall_vertex_south pr le weak rk ident X A P rho f nil b incl h p e u v on g).
    - exact (wall_vertex_north pr le weak rk ident X A P rho f nil b incl h p e u v on g).
  Defined.

  Definition single_first_sample (f : Fac) (b : Reg) (good : solid (cons f nil) b) p
    (e : rk p = 0%nat) (u : cert (walls (cons f nil) b) p)
    (s : Bool) (on : region_member (side f s) p) (g : Sphere 0 -> X) :
    sample (walls (cons f nil) b) p e u (first f b good g) = g (real_chart_pole s).
  Proof.
    exact (single_wall_sample b X (ct b) f b (fun _ => idmap)
      (small_first_ready pr le weak rk X (cons f nil) b good)
      p e u (fun q t => fst (u q t)) s on g).
  Defined.

  Context (l r : Fac) (b : Reg) (good : solid (cons l nil) b)
    (rect : iterated_facet_intersections le (cons r nil) b (solid (cons l nil))).
  Local Notation inner := (walls (cons l nil) b).
  Local Notation prod := (walls (cons r nil) inner).
  Local Notation chart := (small_second_wall_chart pr le weak rk ident X (cons l nil) b good
    (first l b good) (cons r nil) rect).1.
  Definition single_product_sample p (e : rk p = 0%nat) (u : cert prod p)
    (x y : Bool) (onl : region_member (side l x) p) (onr : region_member (side r y) p)
    (g : Sphere 0 -> Sphere 0 -> X) :
    sample prod p e u (chart g) = g (real_chart_pole y) (real_chart_pole x).
  Proof.
    pose (v := fun q (t : le q p) => fst (u q t) : region_member inner q).
    refine (single_wall_sample inner (Sphere 0 -> X) (first l b good) r inner (fun _ => idmap)
      (small_outer_coefficients pr le weak rk ident X (cons l nil) b good
        (first l b good) (cons r nil) b inner (fun _ => idmap) (fun _ => idmap) (fun _ => idmap) rect)
      p e u v y onr g @ _).
    exact (single_first_sample l b good p e v x onl (g (real_chart_pole y))).
  Defined.
End Sample.
