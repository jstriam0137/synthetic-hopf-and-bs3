(** A restriction of wall systems acts on coefficients. Every comparison
    is made with the same wall chart and its full marked boundary data. *)
From HoTT Require Import Basics Types Spaces.List.Core Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.RegionCovers Cochains.RestrictionCoherence
  Geometry.WallUnions Geometry.WallComparison Cochains.EmptySections Geometry.WallModel
  Cochains.SuspensionStages Geometry.WallStages Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section Transfer.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat)
    (ident : forall p, inclusive p p) (X : Type0).
  Local Notation Reg := (DecidableRegion inclusive).
  Local Notation Fac := (DisjointRegionPair inclusive).
  Local Notation sec U := (region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X U : Type0).
  Local Definition res {U V : Reg} (j : region_inclusion U V) : sec V -> sec U :=
    restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X j.
  Local Notation rp := (restriction_path@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X).
  Local Notation clip := (intersect_regions inclusive).
  Local Notation clips := (iterated_facet_intersections@{_ Set Set} inclusive).
  Local Notation walls := (wall_region@{_} inclusive).
  Local Notation support := (wall_support@{_} inclusive).
  Local Notation coeff := (CoefficientChartData@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank X).
  Local Notation model := (wall_model@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X).
  Local Notation stage := (wall_stage@{Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X).
  Local Notation stage_chart := (equiv_suspension_sections proper inclusive weaken rank ident X).
  Local Notation eqr := (stage_equator proper inclusive weaken rank X).
  Context (A B : Reg) (restrict_base : region_inclusion B A)
    (P Q L : Type0) (ch : uniform_loops Q L) (a : P -> Q)
    (rho : P -> sec A) (sigma : Q -> sec B)
    (beta : forall p, res restrict_base (rho p) = sigma (a p)).

  Local Definition inhabited_or_empty (fs : list Fac)
    : wall_sphere@{_} fs + (wall_sphere@{_} fs -> Empty).
  Proof. destruct fs; [right; exact idmap|left; exact North]. Defined.

  Definition wall_chart_restriction (fs : list Fac) :
    forall (b d : Reg) (ib : region_inclusion b A) (id' : region_inclusion d B)
    (sub : region_inclusion d b) (hb : clips fs b (coeff A P rho))
    (hd : clips fs d (coeff B Q sigma)) (g : wall_sphere@{_} fs -> P),
    res (intersect_region_inclusion inclusive sub (support fs)) ((model A P rho fs b ib hb).1 g) =
      (model B Q sigma fs d id' hd).1 (a o g).
  Proof.
    induction fs as [|f fs IH]; intros b d ib id' sub hb hd g.
    - exact (@path_contr _ (empty17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident
        (region_member (walls nil d)) (fun p z => snd z) X) _ _).
    - destruct hb as [hb [hp hn]], hd as [hd [hq hm]].
      pose (S := negative_cover@{_} inclusive fs b f).
      pose (T := negative_cover@{_} inclusive fs d f).
      pose (G := stage A P rho f fs b ib (hb,(hp,hn))).
      pose (K := stage B Q sigma f fs d id' (hd,(hq,hm))).
      pose (u := intersect_region_inclusion inclusive sub (support (cons f fs))).
      pose (l := intersect_region_inclusion inclusive sub
        (region_sum inclusive (support fs) (facet_positive_region inclusive f))).
      pose (r := intersect_region_inclusion inclusive sub (facet_negative_region inclusive f)).
      pose (i := intersect_region_inclusion inclusive r (support fs)).
      pose (b0 := fun p (z : region_member (walls (cons f fs) d) p) => id' p (fst z)).
      pose (ends := fun p =>
        rp (fun q z => ib q (fst (u q z)))
           (fun q z => restrict_base q (b0 q z)) (rho p) @ ap (res b0) (beta p)).
      pose (value := stage_constant_value proper inclusive weaken rank X
        S T u l r i G K a ends).
      pose (sm := Geometry.WallModel.clipped_inside@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} inclusive B id' (facet_negative_region inclusive f)).
      pose (lg := Geometry.WallModel.clipped_inside@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} inclusive A ib (facet_negative_region inclusive f)).
      pose (tail := IH _ _ lg sm r hn hm).
      pose (correct := prescribe_constants (inhabited_or_empty fs) ch (eqr T _ _ K)
        (fun t => res i (eqr S _ _ G t)) (fun t => eqr T _ _ K (a o t)) tail value).
      refine (ap (res u) (wall_stage_computes@{Set Set Set Set Set Set Set Set Set Set Set _ _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X
        A P rho f fs b ib (hb,(hp,hn)) g)^ @ _ @
        wall_stage_computes@{Set Set Set Set Set Set Set Set Set Set Set _ _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} proper inclusive weaken rank ident X
          B Q sigma f fs d id' (hd,(hq,hm)) (a o g)).
      exact (stage_natural proper inclusive weaken rank ident X
        S T u l r i G K a ends correct.1 correct.2 g).
  Defined.
End Transfer.

