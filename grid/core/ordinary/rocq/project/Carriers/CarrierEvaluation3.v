(** Third normalized carrier-reading stage over genuine ordinary environments. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.CarrierExtension
  Cochains.SectionRestriction Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierExtensionData3 Carriers.CarrierEvaluation2
  Foundations.NormalizedMaps Cochains.LocalDomain.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Reading.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D tf tl tw dim (region_member (T p)) X)).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).
  Local Notation Sec V := (region_sections17 tf tl tw dim X V : Type0).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation Env3 := (CarrierEnv3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce2 := (const_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce3 := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re2 := (restrict_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re3 := (restrict_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation co2 U := (cochain2 pr le weak rank U X).
  Local Notation co3 U := (cochain3 pr le weak rank U X).
  Local Notation c2 U := (@const2 C pr le weak rank U X).
  Local Notation c3 U := (@const3 C pr le weak rank U X).
  Local Notation R2 U := (rel2 pr le weak rank U (@paths@{Set} X)).
  Local Notation R3 U := (rel3 pr le weak rank U (@paths@{Set} X)).
  Local Notation M2 := (CarrierModel2 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation read2 := (read_env2 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation keep2 := (keep_env2 pr le weak rank ident tf tl tw dim T inside X solid).

  Local Definition local2 p := local_env2_pair pr le weak rank ident tf tl tw dim T inside X p.
  Local Definition local_unit2 p := local_domain_equiv (carrier_unit tf tl tw dim T X solid p)
    (ce2 (Below p)) (local2 p).
  Local Definition boundary2 (m : M2) p (z : LocalDomain (local2 p).1) : co2 (Below p) :=
    read2 m (Below p) z.2.1.
  Local Definition keep_boundary2 (m : M2) p x :
    R2 (Below p) (c2 (Below p) x) (boundary2 m p (local_unit2 p x)) := keep2 m (Below p) x.
  Definition CarrierChoice2 (m : M2) p : Type0 :=
    normalized_cell (local_unit2 p) (boundary2 m p) (c2 (Below p)) (R2 (Below p))
      (keep_boundary2 m p) (fun x y h => rc2 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition carrier_choice2_contr (m : M2) p : Contr (CarrierChoice2 m p) :=
    unique_carrier_cell (local_unit2 p) (boundary2 m p) (c2 (Below p)) (R2 (Below p))
      (functional2 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep_boundary2 m p) (fun x y h => rc2 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition CarrierModel3 : Type0 := {m : M2 & forall p, rank p = 2%nat -> CarrierChoice2 m p}.
  Definition carrier_models3 : Contr CarrierModel3.
  Proof.
    refine (@istrunc_sigma _ _ _ (carrier_models2 pr le weak rank ident tf tl tw dim T inside X solid) _).
    intro m. snapply contr_forall. intro p. snapply contr_forall. intro r.
    exact (carrier_choice2_contr m p).
  Defined.

  Definition read_env3 (m : CarrierModel3) U (e : Env3 U) : co3 U :=
    (read2 m.1 U e.1; fun p r u =>
      (m.2 p r).1 (e.1.1 p (u p (ident p)); re2 (include_faces pr le weak u) e.1; e.2 (p;r;u))).
  Definition keep_env3 (m : CarrierModel3) U (x : X)
    : R3 U (c3 U x) (read_env3 m U (ce3 U x)) :=
    (keep2 m.1 U x; fun p r u => (m.2 p r).2 x).
  Definition source_env3 (m : CarrierModel3) {U V : Reg} (j : forall p, U p -> V p)
    (e : Env3 V) : res3 pr le weak rank j (read_env3 m V e) = read_env3 m U (re3 j e) := idpath.

  Definition carrier_read3 (m : CarrierModel3) U V
    (program : CarrierProgram3 pr le weak rank ident tl T inside U V) (s : Sec V) : co3 U :=
    read_env3 m U (make_env3 pr le weak rank ident tf tl tw dim T inside X U V program s).
  Definition carrier_keep3 (m : CarrierModel3) U V
    (program : CarrierProgram3 pr le weak rank ident tl T inside U V) (x : X)
    : R3 U (c3 U x) (carrier_read3 m U V program (one V x)) :=
    transport (fun e => R3 U (c3 U x) (read_env3 m U e))
      ((make_env3_pair pr le weak rank ident tf tl tw dim T inside X U V program).2 x)
      (keep_env3 m U x).
End Reading.


