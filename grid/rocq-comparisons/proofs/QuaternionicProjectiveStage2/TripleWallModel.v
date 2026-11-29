(** Three independent opposing-wall systems, with full section histories.
    This extends the checked two-wall chart without adding a new cochain
    level or a new foundational principle. *)
From HoTT Require Import Basics Types Spaces.List.Core.
From SyntheticHopf Require Import Cochains.RegionCovers
  Cochains.RestrictionCoherence Cochains.SectionRestriction
  Geometry.WallUnions Geometry.WallComparison Geometry.WallModel
  Geometry.DoubleWallModel.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section TripleWall.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Local Notation Reg := (DecidableRegion inclusive).
  Local Notation Fac := (DisjointRegionPair inclusive).
  Local Notation sec b := (region_sections17 proper inclusive weaken rank X b).
  Local Notation rr := (restrict_region_sections17 proper inclusive weaken rank X).
  Local Notation coeff := (CoefficientChartData proper inclusive weaken rank X).
  Local Notation clips := (iterated_facet_intersections inclusive).
  Local Notation clip := (intersect_regions inclusive).
  Local Notation walls := (wall_region inclusive).
  Local Notation support := (wall_support inclusive).

  Context (first second : list Fac) (base : Reg).
  Local Notation one b := (walls first b).
  Local Notation two b := (walls second (one b)).
  Local Notation ready1 b := (solid_clips proper inclusive weaken rank X first b).
  Local Notation ready2 b := (clips second b (fun c => ready1 c)).
  Context (all_base : ready2 base).

  Local Definition first_prepared : ready1 base :=
    iterated_intersections_base inclusive second base (fun b => ready1 b) all_base.
  Local Definition first_chart :=
    first_wall_equiv proper inclusive weaken rank ident X first base first_prepared.
  Local Definition second_chart :=
    second_wall_chart proper inclusive weaken rank ident X
      first base first_prepared first_chart second all_base.

  Definition two_wall_inclusion {b d : Reg} (j : region_inclusion b d)
    : region_inclusion (two b) (two d)
    := intersect_region_inclusion inclusive
       (intersect_region_inclusion inclusive j (support first)) (support second).

  Definition two_wall_restriction (b : Reg) (j : region_inclusion b base)
    (hb : ready2 b) : IsEquiv (rr (two_wall_inclusion j)).
  Proof.
    pose (lo := DoubleWallModel.outer_coefficients
      proper inclusive weaken rank ident X first base first_prepared first_chart
      second b (one b) j (fun _ => idmap) (fun _ => idmap) hb).
    pose (hi := DoubleWallModel.outer_coefficients
      proper inclusive weaken rank ident X first base first_prepared first_chart
      second base (one base) (fun _ => idmap)
      (fun _ => idmap) (fun _ => idmap) all_base).
    exact (wall_comparison proper inclusive weaken rank ident X
      second (one b) (one base)
      (intersect_region_inclusion inclusive j (support first))
      (comparisons_from_coefficient proper inclusive weaken rank X
        second (one base) (wall_sphere first -> X) first_chart
        (one b) (one base)
        (intersect_region_inclusion inclusive j (support first)) lo hi)).
  Defined.

  Local Notation P := (wall_sphere second -> wall_sphere first -> X).
  Local Notation outergood := (coeff (two base) P second_chart.1).

  Definition third_wall_coefficients (third : list Fac) :
    forall b u (j : region_inclusion b base)
      (v : region_inclusion u (two b)) (w : region_inclusion (two b) u),
      clips third b (fun b' => ready2 b') -> clips third u outergood.
  Proof.
    induction third as [|f third IH]; intros b u j v w h.
    - change (ready2 b) in h.
      pose (incl := two_wall_inclusion j).
      exists (fun p t => incl p (v p t)).
      refine (@isequiv_compose _ _ _ second_chart.1 _ (rr v o rr incl) _).
      exact (@isequiv_compose (sec (two base)) (sec (two b)) (sec u)
        (rr incl) (two_wall_restriction b j h)
        (rr v) (same_room_restriction proper inclusive weaken rank ident X v w)).
    - refine (IH b u j v w (fst h), (_, _)).
      + apply (IH (clip b (facet_positive_region inclusive f))
          (clip u (facet_positive_region inclusive f)) (fun p t => j p (fst t))).
        * exact (fun p x =>
            (((fst (fst (v p (fst x))), snd x), snd (fst (v p (fst x)))),
              snd (v p (fst x)))).
        * exact (fun p x =>
            (w p ((fst (fst (fst x)), snd (fst x)), snd x), snd (fst (fst x)))).
        * exact (fst (snd h)).
      + apply (IH (clip b (facet_negative_region inclusive f))
          (clip u (facet_negative_region inclusive f)) (fun p t => j p (fst t))).
        * exact (fun p x =>
            (((fst (fst (v p (fst x))), snd x), snd (fst (v p (fst x)))),
              snd (v p (fst x)))).
        * exact (fun p x =>
            (w p ((fst (fst (fst x)), snd (fst x)), snd x), snd (fst (fst x)))).
        * exact (snd (snd h)).
  Defined.

  Definition third_wall_chart (third : list Fac)
    (all_rectangles : clips third base (fun b => ready2 b))
    : WallSectionChart proper inclusive weaken rank X (two base) P second_chart.1
        third (two base) (fun _ => idmap)
    := wall_model proper inclusive weaken rank ident X (two base) P second_chart.1
      third (two base) (fun _ => idmap)
      (third_wall_coefficients third base (two base) (fun _ => idmap)
        (fun _ => idmap) (fun _ => idmap) all_rectangles).
End TripleWall.

Print Assumptions two_wall_restriction.
Print Assumptions third_wall_chart.
