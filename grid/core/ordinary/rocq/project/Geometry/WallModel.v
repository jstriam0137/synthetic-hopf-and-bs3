(** Ordinary cochains on a finite opposing-wall system model functions
    from an iterated suspension, including the disconnected first sphere. *)
From HoTT Require Import Basics Types Limits.Pullback HFiber Homotopy.Suspension Spaces.List.Core.
From SyntheticHopf Require Import Cochains.RegionCovers Cochains.RestrictionCoherence
  Cochains.EmptySections Geometry.WallUnions Geometry.WallComparison Cochains.SuspensionDescent
  Cochains.SuspensionStages.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Local Definition pullback_right_restriction {A L R I : Type}
  {l : A -> L} {r : A -> R} {i : L -> I} {j : R -> I}
  (h : i o l == j o r) (pb : IsPullback h) (e : IsEquiv i) : IsEquiv r.
Proof.
  refine (@isequiv_compose _ _ _ (pullback_corec h) pb pullback_pr2 _).
  refine (@isequiv_compose _ _ _ (equiv_pullback_symm i j) _ pr1 _).
  refine (@isequiv_pr1_contr _ _ _). intro x.
  exact (contr_equiv' (hfiber i (j x))
    (equiv_functor_sigma_id (fun z => equiv_path_inverse _ _))).
Defined.

Fixpoint wall_sphere {C : Type0} {le : C -> C -> Type0}
  (fs : list (DisjointRegionPair le)) : Type0 :=
  match fs with nil => Empty | cons _ rest => Susp (wall_sphere rest) end.

Section Model.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Local Notation Reg := (DecidableRegion inclusive).
  Local Notation sec U := (region_sections17 proper inclusive weaken rank X U).
  Local Notation res := (restrict_region_sections17 proper inclusive weaken rank X).
  Local Notation walls := (wall_region inclusive).
  Local Notation clip := (intersect_regions inclusive).
  Local Notation clips := (iterated_facet_intersections inclusive).
  Local Notation cover_pb := (cover_pullback proper inclusive weaken rank ident X).
  Local Notation cover_sq := (cover_square proper inclusive weaken rank X).
  Context (ambient : Reg) (P : Type0) (rho : P -> sec ambient).
  Local Notation good := (CoefficientChartData proper inclusive weaken rank X ambient P rho).

  Definition wall_reference fs b (j : region_inclusion b ambient)
    : P -> sec (walls fs b) :=
      res (fun p (h : region_member (walls fs b) p) => j p (fst h)) o rho.

  Definition WallSectionChart fs b (j : region_inclusion b ambient) :=
    {e : (wall_sphere fs -> P) <~> sec (walls fs b) &
      forall p, e (fun _ => p) = wall_reference fs b j p}.

  Local Definition clipped_inside {b : Reg} (j : region_inclusion b ambient) (d : Reg)
    : region_inclusion (clip b d) ambient := fun p z => j p (fst z).

  Definition wall_successor (f : DisjointRegionPair inclusive) fs b
    (u : region_inclusion b ambient)
    (hb : clips fs b good)
    (hp : clips fs (clip b (facet_positive_region inclusive f)) good)
    (hn : clips fs (clip b (facet_negative_region inclusive f)) good)
    (tail : WallSectionChart fs (clip b (facet_negative_region inclusive f))
      (clipped_inside u (facet_negative_region inclusive f))) :
    SuspensionStage proper inclusive weaken rank X
      (negative_cover inclusive fs b f) (wall_sphere fs) P.
  Proof.
    pose (bp := clip b (facet_positive_region inclusive f)).
    pose (bn := clip b (facet_negative_region inclusive f)).
    pose (jp := fun p (z : region_member bp p) => fst z : region_member b p).
    pose (cp := positive_cover inclusive fs b f).
    pose (cn := negative_cover inclusive fs b f).
    pose (cmp := comparisons_from_coefficient proper inclusive weaken rank X
      fs ambient P rho bp b jp hp hb).
    pose (er := wall_comparison proper inclusive weaken rank ident X fs bp b jp cmp).
    pose (goodp := iterated_intersections_base inclusive fs bp good hp).
    pose (goodn := iterated_intersections_base inclusive fs bn good hn).
    pose (refm := res (fun p (z : region_member (positive_step inclusive fs b f) p) => u p (fst z)) o rho :
      P -> sec (positive_step inclusive fs b f)).
    pose (rm := res (cover_ru cp)).
    assert (erm : IsEquiv rm).
    { exact (@pullback_right_restriction _ _ _ _ _ rm _ _ _ (cover_pb cp) er). }
    assert (em : IsEquiv refm).
    { refine (@cancelL_isequiv _ _ _ rm refm erm _).
      exact (coefficient_equiv proper inclusive weaken rank X ambient P rho bp goodp
        (clipped_inside u (facet_positive_region inclusive f))). }
    pose (eneg := coefficient_equiv proper inclusive weaken rank X ambient P rho bn goodn
      (clipped_inside u (facet_negative_region inclusive f))).
    exact (Build_SuspensionStage proper inclusive weaken rank X _ cn (wall_sphere fs) P
      (wall_reference (cons f fs) b u) em eneg tail.1 tail.2).
  Defined.

  Definition wall_model fs b (u : region_inclusion b ambient)
    (h : clips fs b good) : WallSectionChart fs b u.
  Proof.
    revert b u h. induction fs as [|f fs rec]; intros b u h.
    - pose (c := empty17 proper inclusive weaken rank ident
        (region_member (walls nil b)) (fun p z => snd z) X).
      assert (e : Contr (Empty -> P)).
      { refine (Build_Contr _ Empty_rec _). intro g. apply path_forall. intros []. }
      refine (@equiv_contr_contr _ _ e c; _).
      intro p. exact (@path_contr _ c _ _).
    - destruct h as [hb [hp hn]].
      pose (G := wall_successor f fs b u hb hp hn
        (rec (clip b (facet_negative_region inclusive f))
          (clipped_inside u (facet_negative_region inclusive f)) hn)).
      refine (equiv_suspension_sections proper inclusive weaken rank ident X G; _).
      intro p. apply suspension_descent_constant.
  Defined.

End Model.

