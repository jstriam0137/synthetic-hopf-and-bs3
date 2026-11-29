(** Vertex sampling commutes with dropping the top two cochain fields. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction Carriers.CarrierVertex.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Definition vertex15_from17 {C : Type0} (pr le : C -> C -> Type0)
  (weak : forall p q, pr p q -> le p q) (rk : C -> nat)
  (U : C -> Type0) (X : Type0) (p : C) (e : rk p = 0%nat) (u : certificate le U p)
  (s : cochain17 pr le weak rk U X) :
  carrier_vertex15 pr le weak rk U X p e u s.1.1 = carrier_vertex17 pr le weak rk U X p e u s := idpath.
