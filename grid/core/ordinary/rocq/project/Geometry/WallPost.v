(** Coefficient naturality of the shared ordinary wall chart. The same
    normalized-loop hypothesis is used by the original chart consumer. *)
From HoTT Require Import Basics Types Spaces.List.Core Homotopy.Suspension.
From SyntheticHopf Require Import Cochains.SectionPost Cochains.RegionCovers
  Geometry.WallUnions Geometry.WallComparison Cochains.EmptySections Geometry.WallModel
  Cochains.SuspensionStages Geometry.WallStages Cochains.PostStages Cochains.PostCovers Homotopy.RetractNormalization.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section Post.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (X Y : Type0) (f : X -> Y).
  Local Notation Reg := (DecidableRegion le).
  Local Notation Fac := (DisjointRegionPair le).
  Local Notation sec A U := (region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank A U : Type0).
  Local Definition post (U : Reg) : sec X U -> sec Y U :=
    post17 pr le weak rank (region_member U) f.
  Local Definition resY {U V : Reg} (j : region_inclusion U V) : sec Y V -> sec Y U :=
    restrict_region_sections17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank Y j.
  Local Notation clip := (intersect_regions le).
  Local Notation clips := (iterated_facet_intersections@{_ Set Set} le).
  Local Notation walls := (wall_region@{_} le).
  Local Notation coeff A := (CoefficientChartData@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank A).
  Local Notation model A := (wall_model@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident A).
  Local Notation stage A := (wall_stage@{Set Set Set Set Set Set Set Set Set Set Set _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident A).
  Local Notation eqr A := (stage_equator pr le weak rank A).
  Context (ambient : Reg) (P Q L : Type0) (ch : uniform_loops Q L) (a : P -> Q)
    (rho : P -> sec X ambient) (sigma : Q -> sec Y ambient)
    (beta : forall p, post ambient (rho p) = sigma (a p)).

  Local Definition inhabited_or_empty (fs : list Fac)
    : wall_sphere@{_} fs + (wall_sphere@{_} fs -> Empty).
  Proof. destruct fs; [right; exact idmap|left; exact North]. Defined.

  Definition wall_chart_post (fs : list Fac) :
    forall (b : Reg) (u : region_inclusion b ambient)
      (hx : clips fs b (coeff X ambient P rho)) (hy : clips fs b (coeff Y ambient Q sigma))
      (g : wall_sphere@{_} fs -> P),
      post (walls fs b) ((model X ambient P rho fs b u hx).1 g) =
        (model Y ambient Q sigma fs b u hy).1 (a o g).
  Proof.
    induction fs as [|wall fs IH]; intros b u hx hy g.
    - exact (@path_contr _ (empty17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident
        (region_member (walls nil b)) (fun p z => snd z) Y) _ _).
    - destruct hx as [hb [hp hn]], hy as [hc [hq hm]].
      pose (W := negative_cover@{_} le fs b wall).
      pose (G := stage X ambient P rho wall fs b u (hb,(hp,hn))).
      pose (K := stage Y ambient Q sigma wall fs b u (hc,(hq,hm))).
      pose (to_ambient := fun q (z : region_member (walls (cons wall fs) b) q) =>
        u q (fst z)).
      pose (ends := fun p => coefficient_restriction pr le weak rank f to_ambient (rho p)
        @ ap (resY to_ambient) (beta p)).
      pose (value := post_stage_constant pr le weak rank X Y f W G K a ends).
      pose (negative := Geometry.WallModel.clipped_inside@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} le ambient u (facet_negative_region le wall)).
      pose (tail := IH _ negative hn hm).
      pose (correct := prescribe_constants (inhabited_or_empty fs) ch (eqr Y W _ _ K)
        (fun t => post (cover_overlap W) (eqr X W _ _ G t))
        (fun t => eqr Y W _ _ K (a o t)) tail value).
      refine (ap (post (walls (cons wall fs) b))
        (wall_stage_computes@{Set Set Set Set Set Set Set Set Set Set Set _ _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident X
          ambient P rho wall fs b u (hb,(hp,hn)) g)^ @ _ @
        wall_stage_computes@{Set Set Set Set Set Set Set Set Set Set Set _ _ _ Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank ident Y
          ambient Q sigma wall fs b u (hc,(hq,hm)) (a o g)).
      exact (post_stage_natural pr le weak rank ident X Y f W G K a ends correct.1 correct.2 g).
  Defined.
End Post.

