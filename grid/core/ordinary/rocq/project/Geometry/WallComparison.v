(** Compare wall unions through the same finite list of opposing facets. *)
From HoTT Require Import Basics Types Spaces.List.Core.
From SyntheticHopf Require Import Cochains.RestrictionCoherence Cochains.RegionCovers
  Geometry.WallUnions Cochains.EmptySections Cochains.RelativeExcision.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section Compare.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Local Notation Reg := (DecidableRegion inclusive).
  Local Notation sec U := (region_sections17 proper inclusive weaken rank X U).
  Local Notation res := (restrict_region_sections17 proper inclusive weaken rank X).
  Local Notation clip := (intersect_regions inclusive).
  Local Notation walls := (wall_region inclusive).
  Local Notation support := (wall_support inclusive).
  Local Notation clips := (iterated_facet_intersections inclusive).

  Definition intersect_region_inclusion {a b : Reg} (j : region_inclusion a b) (d : Reg)
    : region_inclusion (clip a d) (clip b d) := fun p h => (j p (fst h),snd h).

  Fixpoint OrdinaryWallComparisons (fs : list (DisjointRegionPair inclusive))
    {lo hi : Reg} (j : region_inclusion lo hi) : Type :=
    match fs with
    | nil => IsEquiv (res j)
    | cons f rest => OrdinaryWallComparisons rest j *
        (OrdinaryWallComparisons rest (intersect_region_inclusion j (facet_positive_region inclusive f)) *
         OrdinaryWallComparisons rest (intersect_region_inclusion j (facet_negative_region inclusive f)))
    end.

  Definition comparison_root fs {lo hi : Reg} (j : region_inclusion lo hi)
    : OrdinaryWallComparisons fs j -> IsEquiv (res j).
  Proof. induction fs as [|f rest IH]; intro h; [exact h|exact (IH (fst h))]. Defined.

  Definition comparisons_from_clips (fs : list (DisjointRegionPair inclusive))
    (Qlo Qhi : Reg -> Type)
    (test : forall lo hi (j : region_inclusion lo hi), Qlo lo -> Qhi hi -> IsEquiv (res j))
    (lo hi : Reg) (j : region_inclusion lo hi)
    (l : clips fs lo Qlo) (h : clips fs hi Qhi) : OrdinaryWallComparisons fs j.
  Proof.
    revert lo hi j l h. induction fs as [|f fs IH]; intros lo hi j l h.
    - exact (test lo hi j l h).
    - destruct l as [l [lp ln]], h as [h [hp hn]].
      exact (IH _ _ j l h,
        (IH _ _ (intersect_region_inclusion j (facet_positive_region inclusive f)) lp hp,
         IH _ _ (intersect_region_inclusion j (facet_negative_region inclusive f)) ln hn)).
  Defined.

  Definition CoefficientChartData (ambient : Reg) (P : Type0)
    (rho : P -> sec ambient) (b : Reg) :=
    {j : region_inclusion b ambient & IsEquiv (res j o rho)}.

  Definition coefficient_equiv (ambient : Reg) (P : Type0)
    (rho : P -> sec ambient) (b : Reg)
    (room : CoefficientChartData ambient P rho b) (j : region_inclusion b ambient)
    : IsEquiv (res j o rho).
  Proof.
    refine (@isequiv_homotopic _ _ (res room.1 o rho) _ room.2 _).
    intro p. exact (restriction_path proper inclusive weaken rank X room.1 j (rho p)).
  Defined.

  Definition comparisons_from_coefficient fs (ambient : Reg)
    (P : Type0) (rho : P -> sec ambient) (lo hi : Reg) (j : region_inclusion lo hi)
    (l : clips fs lo (CoefficientChartData ambient P rho))
    (h : clips fs hi (CoefficientChartData ambient P rho)) : OrdinaryWallComparisons fs j.
  Proof.
    refine (comparisons_from_clips fs _ _ _ lo hi j l h).
    intros a b i [wa ea] [wb eb].
    refine (@cancelR_isequiv _ _ _ (res wb o rho) (res i) eb _).
    refine (@isequiv_homotopic _ _ (res wa o rho) _ ea _).
    intro p. exact (restriction_path proper inclusive weaken rank X
      wa (fun q u => wb q (i q u)) (rho p)).
  Defined.

  Definition wall_comparison fs (lo hi : Reg) (j : region_inclusion lo hi)
    (all : OrdinaryWallComparisons fs j)
    : IsEquiv (res (intersect_region_inclusion j (support fs))).
  Proof.
    revert lo hi j all. induction fs as [|f rest IH]; intros lo hi j all.
    - pose (ca := empty17 proper inclusive weaken rank ident
        (region_member (walls nil hi)) (fun p u => snd u) X).
      pose (cb := empty17 proper inclusive weaken rank ident
        (region_member (walls nil lo)) (fun p u => snd u) X).
      exact (@isequiv_contr_contr _ _ ca cb _).
    - destruct all as [h [hp hn]].
      set (jp := intersect_region_inclusion j (facet_positive_region inclusive f)).
      set (jn := intersect_region_inclusion j (facet_negative_region inclusive f)).
      pose (sl := intersect_region_inclusion j (support rest)).
      pose (sp := intersect_region_inclusion jp (support rest)).
      pose (sn := intersect_region_inclusion jn (support rest)).
      pose (sm := intersect_region_inclusion j
        (region_sum inclusive (support rest) (facet_positive_region inclusive f))).
      assert (em : IsEquiv (res sm)).
      { exact (relative_excision proper inclusive weaken rank ident X
          (positive_cover inclusive rest hi f) (positive_cover inclusive rest lo f)
          sm sl jp sp (IH _ _ j h) (comparison_root rest jp hp) (IH _ _ jp hp)). }
      exact (relative_excision proper inclusive weaken rank ident X
        (negative_cover inclusive rest hi f) (negative_cover inclusive rest lo f)
        (intersect_region_inclusion j _) sm jn sn
        em (comparison_root rest jn hn) (IH _ _ jn hn)).
  Qed.
End Compare.

