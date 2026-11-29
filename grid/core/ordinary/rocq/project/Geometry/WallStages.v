(** The ordinary wall model is exactly the marked suspension stage used
    for naturality. This is a presentation of the same chart. *)
From HoTT Require Import Basics Types Limits.Pullback Spaces.List.Core Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.RegionCovers Geometry.WallUnions Geometry.WallComparison
  Geometry.WallModel Cochains.SuspensionStages Cochains.SectionRestriction.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section Presentation.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Local Notation Reg := (DecidableRegion inclusive).
  Local Notation sec U := (region_sections17 proper inclusive weaken rank X U : Type0).
  Local Definition res {U V : Reg} (j : region_inclusion U V) : sec V -> sec U :=
    restrict_region_sections17 proper inclusive weaken rank X j.
  Local Notation clip := (intersect_regions inclusive).
  Local Notation walls := (wall_region inclusive).
  Local Notation clips := (iterated_facet_intersections inclusive).
  Local Notation pb := (cover_pullback proper inclusive weaken rank ident X).
  Context (ambient : Reg) (P : Type0) (rho : P -> sec ambient).
  Local Notation good := (CoefficientChartData proper inclusive weaken rank X ambient P rho).
  Local Notation model := (wall_model proper inclusive weaken rank ident X ambient P rho).
  Local Notation reference := (wall_reference proper inclusive weaken rank X ambient P rho).
  Context (f : DisjointRegionPair inclusive) (rest : list (DisjointRegionPair inclusive))
    (b : Reg) (u : region_inclusion b ambient).
  Local Notation fs := (cons f rest).
  Local Notation bp := (clip b (facet_positive_region inclusive f)).
  Local Notation bn := (clip b (facet_negative_region inclusive f)).
  Local Notation data := (clips fs b good).
  Local Notation to_neg := (Geometry.WallModel.clipped_inside inclusive ambient u (facet_negative_region inclusive f)).
  Local Notation W := (negative_cover inclusive rest b f).

  Definition wall_stage (h : data) :
    SuspensionStage proper inclusive weaken rank X W (wall_sphere rest) P.
  Proof.
    destruct h as [hb [hp hn]].
    exact (wall_successor proper inclusive weaken rank ident X ambient P rho
      f rest b u hb hp hn (model rest bn to_neg hn)).
  Defined.

  Local Opaque wall_successor.
  Definition wall_stage_computes (h : data) (g : wall_sphere fs -> P) :
    equiv_suspension_sections proper inclusive weaken rank ident X (wall_stage h) g =
      (model fs b u h).1 g.
  Proof.
    destruct h as [hb [hp hn]].
    unfold wall_stage, wall_model. cbn [list_rect]. reflexivity.
  Defined.

End Presentation.

