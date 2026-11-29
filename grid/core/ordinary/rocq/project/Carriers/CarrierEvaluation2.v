(** The first two full ordinary carrier-reading stages. Choices retain
    relational normalization, including the next layer's compatibility. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.CochainMatching Carriers.CarrierExtension
  Cochains.SectionRestriction Cochains.RegionCovers Carriers.CarrierRestrictionData2
  Carriers.CarrierExtensionData2 Foundations.NormalizedMaps Cochains.LocalDomain.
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
  Local Notation Env1 := (CarrierEnv1 tf tl tw dim T X).
  Local Notation Env2 := (CarrierEnv2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce1 := (const_env1 tf tl tw dim T X).
  Local Notation ce2 := (const_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re1 := (restrict_env1 tf tl tw dim T X).
  Local Notation re2 := (restrict_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation co1 U := (cochain1 pr le weak rank U X).
  Local Notation co2 U := (cochain2 pr le weak rank U X).
  Local Notation c1 U := (@const1 C pr le weak rank U X).
  Local Notation c2 U := (@const2 C pr le weak rank U X).
  Local Notation R1 U := (rel1 pr le weak rank U (@paths@{Set} X)).
  Local Notation R2 U := (rel2 pr le weak rank U (@paths@{Set} X)).
  Definition carrier_unit p : X <~> Sec (T p) := Build_Equiv _ _ (one (T p)) (solid p).

  Local Definition boundary0 p (_ : Sec (T p)) : cochain0 (Below p) X := tt.
  Local Definition keep0 p x : rel0 (Below p) (@paths@{Set} X)
    (const0 (Below p) x) (boundary0 p (one (T p) x)) := tt.
  Definition CarrierChoice0 p : Type0 := normalized_cell (carrier_unit p) (boundary0 p)
    (@const0 C (Below p) X) (rel0 (Below p) (@paths@{Set} X)) (keep0 p)
    (fun x y h => rc0 (Below p) (@paths@{Set} X) h).
  Definition carrier_choice0_contr p : Contr (CarrierChoice0 p) :=
    unique_carrier_cell (carrier_unit p) (boundary0 p)
      (@const0 C (Below p) X) (rel0 (Below p) (@paths@{Set} X)) (functional0 (@paths@{Set} X) (Below p))
      (keep0 p) (fun x y h => rc0 (Below p) (@paths@{Set} X) h).
  Definition CarrierModel1 : Type0 := forall p, rank p = 0%nat -> CarrierChoice0 p.
  Definition carrier_models1 : Contr CarrierModel1.
  Proof. unfold CarrierModel1. snapply contr_forall. intro p. snapply contr_forall. intro h.
    exact (carrier_choice0_contr p). Defined.

  Definition read_env1 (m : CarrierModel1) (U : Reg) (e : Env1 U) : co1 U :=
    (tt; fun p r u => (m p r).1 (e p (u p (ident p)))).
  Definition keep_env1 (m : CarrierModel1) (U : Reg) (x : X)
    : R1 U (c1 U x) (read_env1 m U (ce1 U x)) :=
    (tt; fun p r u => (m p r).2 x).
  Definition source_env1 (m : CarrierModel1) {U V : Reg} (j : forall p, U p -> V p)
    (e : Env1 V) : res1 pr le weak rank j (read_env1 m V e) = read_env1 m U (re1 j e) := idpath.

  Local Definition local1 p := local_env1_pair pr tf tl tw dim T inside X p.
  Local Definition local_unit1 p := local_domain_equiv (carrier_unit p) (ce1 (Below p)) (local1 p).
  Local Definition boundary1 (m : CarrierModel1) p (z : LocalDomain (local1 p).1)
    : co1 (Below p) := read_env1 m (Below p) z.2.1.
  Local Definition keep1 (m : CarrierModel1) p x :
    R1 (Below p) (c1 (Below p) x) (boundary1 m p (local_unit1 p x)) := keep_env1 m (Below p) x.
  Definition CarrierChoice1 (m : CarrierModel1) p : Type0 :=
    normalized_cell (local_unit1 p) (boundary1 m p) (c1 (Below p)) (R1 (Below p))
      (keep1 m p) (fun x y h => rc1 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition carrier_choice1_contr (m : CarrierModel1) p : Contr (CarrierChoice1 m p) :=
    unique_carrier_cell (local_unit1 p) (boundary1 m p) (c1 (Below p)) (R1 (Below p))
      (functional1 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep1 m p) (fun x y h => rc1 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition CarrierModel2 : Type0 := {m : CarrierModel1 & forall p, rank p = 1%nat -> CarrierChoice1 m p}.
  Definition carrier_models2 : Contr CarrierModel2.
  Proof.
    refine (@istrunc_sigma _ _ _ carrier_models1 _). intro m.
    snapply contr_forall. intro p. snapply contr_forall. intro r. exact (carrier_choice1_contr m p).
  Defined.

  Definition read_env2 (m : CarrierModel2) (U : Reg) (e : Env2 U) : co2 U :=
    (read_env1 m.1 U e.1; fun p r u =>
      (m.2 p r).1 (e.1 p (u p (ident p)); re1 (include_faces pr le weak u) e.1; e.2 p r u)).
  Definition keep_env2 (m : CarrierModel2) (U : Reg) (x : X)
    : R2 U (c2 U x) (read_env2 m U (ce2 U x)) :=
    (keep_env1 m.1 U x; fun p r u => (m.2 p r).2 x).
  Definition source_env2 (m : CarrierModel2) {U V : Reg} (j : forall p, U p -> V p)
    (e : Env2 V) : res2 pr le weak rank j (read_env2 m V e) = read_env2 m U (re2 j e) := idpath.

  Definition carrier_read2 (m : CarrierModel2) U V
    (program : CarrierProgram2 pr le weak rank ident tl T inside U V) (s : Sec V) : co2 U :=
    read_env2 m U (make_env2 pr le weak rank ident tf tl tw dim T inside X U V program s).
  Definition carrier_keep2 (m : CarrierModel2) U V
    (program : CarrierProgram2 pr le weak rank ident tl T inside U V) (x : X)
    : R2 U (c2 U x) (carrier_read2 m U V program (one V x)) :=
    transport (fun e => R2 U (c2 U x) (read_env2 m U e))
      (make_env2_constant pr le weak rank ident tf tl tw dim T inside X U V program x)
      (keep_env2 m U x).
End Reading.


