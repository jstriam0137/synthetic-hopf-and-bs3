(** Pole readback for the shared ordinary wall chart. *)
From HoTT Require Import Basics Types Limits.Pullback Homotopy.Suspension Spaces.List.Core.
From SyntheticHopf Require Import Cochains.RegionCovers Geometry.WallUnions Geometry.WallComparison
  Geometry.WallModel Geometry.WallStages Cochains.SuspensionStages Cochains.SuspensionDescent Cochains.StagePoles.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section Descent.
  Context `{Funext} {Z P A L R I : Type}
    (l : A -> L) (r : A -> R) (i : L -> I) (j : R -> I)
    (s : i o l == j o r) (pb : IsPullback s)
    (ref : P -> A) (el : IsEquiv (l o ref)) (er : IsEquiv (r o ref))
    (e : (Z -> P) <~> I) (c : forall p, e (fun _ => p) = i (l (ref p))).
  Local Notation model := (suspension_descent_model l r i j s pb ref el er e c).
  Definition descent_south (f : Susp Z -> P) : r (model f) = r (ref (f South)) :=
    ap pullback_pr2 (eisretr (equiv_ispullback s pb) _).
  Definition descent_north (f : Susp Z -> P) : l (model f) = l (ref (f North)) :=
    ap pullback_pr1 (eisretr (equiv_ispullback s pb) _).
End Descent.

Section Walls.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Local Notation Reg := (DecidableRegion inclusive).
  Local Notation sec U := (region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X U : Type0).
  Local Definition res {U V : Reg} (j : region_inclusion U V) : sec V -> sec U :=
    restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X j.
  Context (ambient : Reg) (P : Type0) (rho : P -> sec ambient)
    (f : DisjointRegionPair inclusive) (rest : list (DisjointRegionPair inclusive))
    (b : Reg) (u : region_inclusion b ambient)
    (h : iterated_facet_intersections@{_ Set Set} inclusive (cons f rest) b
      (CoefficientChartData@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X ambient P rho)).
  Local Notation W := (negative_cover@{_} inclusive rest b f).
  Local Notation chart := (wall_model@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X
    ambient P rho (cons f rest) b u h).1.
  Local Notation ref := (wall_reference@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _} proper inclusive weaken rank X ambient P rho (cons f rest) b u).

  Local Definition wall_reference_equation p :
    stage_reference proper inclusive weaken rank X W (wall_sphere@{_} rest) P
      (wall_stage@{Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X ambient P rho f rest b u h) p = ref p.
  Proof. destruct h as [hb [hp hn]]. reflexivity. Defined.

  Definition wall_south (g : wall_sphere@{_} (cons f rest) -> P) :
    res (cover_ru W) (chart g) = res (cover_ru W) (ref (g South)).
  Proof.
    refine (ap (res (cover_ru W))
      (wall_stage_computes@{Set Set Set Set Set Set Set Set Set Set Set _ _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X
        ambient P rho f rest b u h g)^ @ _).
    exact (stage_south proper inclusive weaken rank ident X W
      (wall_stage@{Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X ambient P rho f rest b u h) g
      @ ap (res (cover_ru W)) (wall_reference_equation (g South))).
  Defined.

  Definition wall_north (g : wall_sphere@{_} (cons f rest) -> P) :
    res (cover_lu W) (chart g) = res (cover_lu W) (ref (g North)).
  Proof.
    refine (ap (res (cover_lu W))
      (wall_stage_computes@{Set Set Set Set Set Set Set Set Set Set Set _ _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X
        ambient P rho f rest b u h g)^ @ _).
    exact (stage_north proper inclusive weaken rank ident X W
      (wall_stage@{Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X ambient P rho f rest b u h) g
      @ ap (res (cover_lu W)) (wall_reference_equation (g North))).
  Defined.
End Walls.

