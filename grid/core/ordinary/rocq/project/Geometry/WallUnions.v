(** Finite wall unions.  A sum of membership witnesses is reflected into
    an ordinary decidable hProp; it is not assumed proof irrelevant. *)
From HoTT Require Import Basics Types Spaces.List.Core.
From SyntheticHopf Require Import Cochains.Incidence Cochains.RegionCovers.
Unset Allow StrictProp.
Local Open Scope type_scope.
Local Set Universe Minimization ToSet.

Section Regions.
  Context {C : Type0} (le : C -> C -> Type0).
  Local Notation Reg := (DecidableRegion le).

  Definition intersect_regions (b d : Reg) : Reg.
  Proof.
    refine (@Build_DecidableRegion C le (fun p => region_member b p * region_member d p) _ _ _).
    - intro p. pose (region_decision b p). pose (region_decision d p). exact _.
    - intros p q h u. exact (region_closed b p q h (fst u), region_closed d p q h (snd u)).
  Defined.

  Definition union_decision (b d : Reg) p
    : Decidable (region_member b p + region_member d p).
  Proof.
    destruct (region_decision b p) as [h|no].
    - left. exact (inl h).
    - destruct (region_decision d p) as [h|no'].
      + left. exact (inr h).
      + right. intros [h|h]; [exact (no h)|exact (no' h)].
  Defined.

  Definition region_sum (b d : Reg) : Reg.
  Proof.
    refine (@Build_DecidableRegion C le
      (fun p => incidence_verdict (union_decision b d p)) _ _ _).
    - intro p. apply incidence_verdict_hprop.
    - intro p. destruct (union_decision b d p); exact _.
    - intros p q h u. apply incidence_mark.
      destruct (incidence_read (union_decision b d q) u) as [v|v].
      + left. exact (region_closed b p q h v).
      + right. exact (region_closed d p q h v).
  Defined.

  Definition union_mark {b d : Reg} p
    := incidence_mark (union_decision b d p).
  Definition union_read {b d : Reg} p
    := incidence_read (union_decision b d p).

  Definition empty_region : Reg := @Build_DecidableRegion C le
    (fun _ => Empty) (fun _ => _) (fun _ => inr idmap) (fun _ _ _ => idmap).

  Record DisjointRegionPair := {
    facet_positive_region : Reg;
    facet_negative_region : Reg;
    facets_disjoint : forall p, region_member facet_positive_region p ->
      region_member facet_negative_region p -> Empty
  }.

  Fixpoint wall_support (fs : list DisjointRegionPair) : Reg :=
    match fs with
    | nil => empty_region
    | cons f rest => region_sum
        (region_sum (wall_support rest) (facet_positive_region f))
        (facet_negative_region f)
    end.
  Definition wall_region (fs : list DisjointRegionPair) (b : Reg)
    := intersect_regions b (wall_support fs).
  Definition positive_step fs b f
    := intersect_regions b (region_sum (wall_support fs) (facet_positive_region f)).

  Fixpoint iterated_facet_intersections (fs : list DisjointRegionPair) (b : Reg) (Q : Reg -> Type) : Type :=
    match fs with
    | nil => Q b
    | cons f rest => iterated_facet_intersections rest b Q *
        (iterated_facet_intersections rest (intersect_regions b (facet_positive_region f)) Q *
         iterated_facet_intersections rest (intersect_regions b (facet_negative_region f)) Q)
    end.
  Fixpoint iterated_intersections_base fs b Q : iterated_facet_intersections fs b Q -> Q b :=
    match fs as s return iterated_facet_intersections s b Q -> Q b with
    | nil => idmap
    | cons _ rest => fun h => iterated_intersections_base rest b Q (fst h)
    end.

  Definition positive_cover fs b f : BinaryRegionCover (positive_step fs b f).
  Proof.
    refine (@Build_BinaryRegionCover C le _ (wall_region fs b) (intersect_regions b (facet_positive_region f))
      (wall_region fs (intersect_regions b (facet_positive_region f))) _ _ _ _ _ _).
    - intros p [v w]. exact (v, union_mark p (inl w)).
    - intros p [v w]. exact (v, union_mark p (inr w)).
    - intros p [[v s] w]. exact (v,w).
    - intros p [v w]. exact v.
    - intros p [_ w] v. exact (v,w).
    - intros p [v w]. destruct (union_read p w) as [a|a];
        [left|right]; exact (v,a).
  Defined.

  Definition negative_cover fs b f : BinaryRegionCover (wall_region (cons f fs) b).
  Proof.
    refine (@Build_BinaryRegionCover C le _ (positive_step fs b f) (intersect_regions b (facet_negative_region f))
      (wall_region fs (intersect_regions b (facet_negative_region f))) _ _ _ _ _ _).
    - intros p [v w]. exact (v, union_mark p (inl w)).
    - intros p [v w]. exact (v, union_mark p (inr w)).
    - intros p [[v s] w]. exact (v, union_mark p (inl w)).
    - intros p [v w]. exact v.
    - intros p [_ w] v. destruct (union_read p w) as [a|a].
      + exact (v,a).
      + exact (Empty_rec (facets_disjoint f p a (snd v))).
    - intros p [v w]. destruct (union_read p w) as [a|a];
        [left|right]; exact (v,a).
  Defined.
End Regions.

