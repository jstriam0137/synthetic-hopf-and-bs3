(** Iterate the same ordinary wall descent in two independent sets of
    coordinates. No strict proof irrelevance is used to compare inclusions. *)
From HoTT Require Import Basics Types Spaces.List.Core.
From SyntheticHopf Require Import Cochains.RegionCovers Cochains.RestrictionCoherence
  Geometry.WallUnions Geometry.WallComparison Geometry.WallModel Cochains.SectionRestriction
  Cochains.SectionExpansion Cochains.Regions.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section DoubleWall.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Local Notation Reg := (DecidableRegion inclusive).
  Local Notation Fac := (DisjointRegionPair inclusive).
  Local Notation sec b := (region_sections17 proper inclusive weaken rank X b).
  Local Notation ct b := (@const17 C proper inclusive weaken rank (region_member b) X).
  Local Notation rr := (restrict_region_sections17 proper inclusive weaken rank X).
  Local Notation coeff := (CoefficientChartData proper inclusive weaken rank X).
  Local Notation clips := (iterated_facet_intersections inclusive).
  Local Notation clip := (intersect_regions inclusive).
  Local Notation walls := (wall_region inclusive).
  Local Notation support := (wall_support inclusive).
  Local Notation rpath := (restriction_path proper inclusive weaken rank X).

  Definition solid_room (b : Reg) := IsEquiv (ct b).
  Local Notation solid := solid_room.
  Definition solid_clips (fs : list Fac) (b : Reg) := clips fs b solid.

  Definition same_room_restriction {b d : Reg}
    (j : region_inclusion b d) (back : region_inclusion d b) : IsEquiv (rr j).
  Proof.
    refine (relative_restriction17 proper inclusive weaken rank
      (region_member b) (region_member d) j _ X _).
    - intro p. exact (certificate_decision inclusive (region_member b)
        ident (region_closed b) p (region_decision b p)).
    - apply same_lower_cells.
      intros p _ u q h. exact (back q (u q h)).
  Defined.

  Local Definition solid_comparison (b d : Reg) (j : region_inclusion b d)
    (eb : solid b) (ed : solid d) : IsEquiv (rr j)
    := @cancelR_isequiv _ _ _ (ct d) (rr j) ed eb.

  Local Definition wall_solid_comparison (fs : list Fac) (b d : Reg)
    (j : region_inclusion b d) (hb : solid_clips fs b)
    (hd : solid_clips fs d)
    : IsEquiv (rr (intersect_region_inclusion inclusive j (support fs))) :=
    wall_comparison proper inclusive weaken rank ident X fs b d j
      (comparisons_from_clips proper inclusive weaken rank X fs
        solid solid solid_comparison b d j hb hd).

  Local Definition solid_coefficients fs base :
    forall b (j : region_inclusion b base), clips fs b solid ->
      clips fs b (coeff base X (ct base)).
  Proof.
    induction fs as [|f fs IH]; intros b j h; cbn [iterated_facet_intersections] in *.
    - exact (j;h).
    - exact (IH b j (fst h),
        (IH (clip b (facet_positive_region inclusive f)) (fun p x => j p (fst x)) (fst (snd h)),
         IH (clip b (facet_negative_region inclusive f)) (fun p x => j p (fst x)) (snd (snd h)))).
  Defined.

  Local Opaque cochain17 const17 res17 wall_model solid_coefficients
    wall_solid_comparison solid_room.
  Context (left : list Fac) (base : Reg).
  Local Notation boundary b := (walls left b).
  Local Notation ready b := (solid_clips left b).
  Context (all_base : ready base).
  Local Definition first_ready : clips left base (coeff base X (ct base)) :=
    solid_coefficients left base base (fun _ => idmap) all_base.
  Definition first_wall_chart :
    WallSectionChart proper inclusive weaken rank X base X (ct base) left base (fun _ => idmap) :=
    wall_model proper inclusive weaken rank ident X base X (ct base)
      left base (fun _ => idmap) first_ready.
  Local Notation P := (wall_sphere left -> X).
  Definition first_wall_equiv : P <~> sec (boundary base) := first_wall_chart.1.
  Definition first_wall_constant (x : X)
    : first_wall_equiv (fun _ => x) = ct (boundary base) x := first_wall_chart.2 x.
  Definition first_wall_restrict (b : Reg) (j : region_inclusion b base) (hb : ready b)
    : IsEquiv (rr (intersect_region_inclusion inclusive j (support left))) :=
    wall_solid_comparison left b base j hb all_base.

  Section WithFirstChart.
    Context (rho : P <~> sec (boundary base)).
    Local Notation outergood := (coeff (boundary base) P rho).

    Local Definition outer_coefficients (right : list Fac) :
      forall b u (j : region_inclusion b base)
        (v : region_inclusion u (boundary b)) (w : region_inclusion (boundary b) u),
        clips right b (fun b' => ready b') -> clips right u outergood.
    Proof.
      induction right as [|f right IH]; intros b u j v w h.
      - change (ready b) in h.
        pose (incl := intersect_region_inclusion inclusive j (support left)).
        exists (fun p t => incl p (v p t)).
        refine (@isequiv_compose _ _ _ rho _ (rr v o rr incl) _).
        assert (ei : IsEquiv (rr incl)) by exact (wall_solid_comparison left b base j h all_base).
        exact (@isequiv_compose (sec (boundary base)) (sec (boundary b)) (sec u) (rr incl) ei
          (rr v) (@same_room_restriction u (boundary b) v w)).
      - refine (IH b u j v w (fst h), (_, _)).
        1: apply (IH (clip b (facet_positive_region inclusive f))
             (clip u (facet_positive_region inclusive f)) (fun p t => j p (fst t))).
        4: apply (IH (clip b (facet_negative_region inclusive f))
             (clip u (facet_negative_region inclusive f)) (fun p t => j p (fst t))).
        all: try exact (fun p x => ((fst (v p (fst x)),snd x),snd (v p (fst x)))).
        all: try exact (fun p x => (w p (fst (fst x),snd x),snd (fst x))).
        + exact (fst (snd h)).
        + exact (snd (snd h)).
    Defined.

    Definition second_wall_chart (right : list Fac)
      (all_rectangles : clips right base (fun b => ready b)) :=
      wall_model proper inclusive weaken rank ident X (boundary base) P rho
        right (boundary base) (fun _ => idmap)
        (outer_coefficients right base (boundary base) (fun _ => idmap)
          (fun _ => idmap) (fun _ => idmap) all_rectangles).
  End WithFirstChart.
End DoubleWall.

