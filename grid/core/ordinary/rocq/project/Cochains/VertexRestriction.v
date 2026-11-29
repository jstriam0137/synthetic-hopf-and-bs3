(** Evaluating a restricted 17-stage section at a vertex is computed
    directly by the mapped certificate. This equation avoids unfolding
    chart data when a pole readback has a large concrete coefficient. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction Cochains.RegionCovers
  Carriers.CarrierVertex.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Definition vertex17_restricted {C : Type0} (pr le : C -> C -> Type0)
  (weak : forall p q, pr p q -> le p q) (rank : C -> nat) (X : Type0)
  {U V : DecidableRegion le} (j : region_inclusion U V) p (r : rank p = 0%nat)
  (u : certificate le (region_member U) p) (s : region_sections17 pr le weak rank X V) :
  carrier_vertex17 pr le weak rank (region_member U) X p r u (restrict_region_sections17 pr le weak rank X j s)
    = carrier_vertex17 pr le weak rank (region_member V) X p r (map_certificate le j u) s := idpath.

