(** Fourth ordinary environment type and its normalized reader.
    The actual global input maker at four remains a separate obligation. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.CarrierExtension
  Cochains.SectionRestriction Cochains.RegionCovers Carriers.CarrierRestrictionData2
  Carriers.CarrierRestrictionData3 Carriers.CarrierExtensionData2 Carriers.CarrierExtensionData3
  Carriers.CarrierEvaluation2 Carriers.CarrierEvaluation3 Foundations.NormalizedMaps
  Cochains.LocalDomain Cochains.RelationPaths.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Environment.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Ambient := (DecidableRegion tl).
  Local Notation Below := (proper_region pr).
  Local Notation Sec V := (region_sections17 tf tl tw dim X V : Type0).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation Env3 := (CarrierEnv3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce3 := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re3 := (restrict_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation local3 := (local_env3_pair pr le weak rank ident tf tl tw dim T inside X).

  Definition CarrierIndex3 U := {p : C & {_ : rank p = 3%nat & certificate le U p}}.
  Definition env3_at U (e : Env3 U) p (u : U p) : Sec (T p) := e.1.1 p u.
  Definition CarrierEnv4 U : Type0 :=
    {e : Env3 U & forall z : CarrierIndex3 U,
      re3 (include_faces pr le weak z.2.2) e =
      (local3 z.1).1 (env3_at U e z.1 (z.2.2 z.1 (ident z.1)))}.
  Definition const_env4 U (x : X) : CarrierEnv4 U :=
    (ce3 U x; fun z => (local3 z.1).2 x).
  Definition restrict_env4 {U V : Reg} (j : forall p, U p -> V p)
    (e : CarrierEnv4 V) : CarrierEnv4 U :=
    (re3 j e.1; fun z : CarrierIndex3 U =>
      e.2 ((z.1; z.2.1; map_certificate le j z.2.2) : CarrierIndex3 V)).
End Environment.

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
  Local Notation Env4 := (CarrierEnv4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce3 := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce4 := (const_env4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re3 := (restrict_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re4 := (restrict_env4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation co3 U := (cochain3 pr le weak rank U X).
  Local Notation co4 U := (cochain4 pr le weak rank U X).
  Local Notation c3 U := (@const3 C pr le weak rank U X).
  Local Notation c4 U := (@const4 C pr le weak rank U X).
  Local Notation R3 U := (rel3 pr le weak rank U (@paths@{Set} X)).
  Local Notation R4 U := (rel4 pr le weak rank U (@paths@{Set} X)).
  Local Notation M3 := (CarrierModel3 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation read3 := (read_env3 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation keep3 := (keep_env3 pr le weak rank ident tf tl tw dim T inside X solid).

  Local Definition local3 p := local_env3_pair pr le weak rank ident tf tl tw dim T inside X p.
  Local Definition local_unit3 p := local_domain_equiv (carrier_unit tf tl tw dim T X solid p)
    (ce3 (Below p)) (local3 p).
  Local Definition boundary3 (m : M3) p (z : LocalDomain (local3 p).1) : co3 (Below p) :=
    read3 m (Below p) z.2.1.
  Local Definition keep_boundary3 (m : M3) p x :
    R3 (Below p) (c3 (Below p) x) (boundary3 m p (local_unit3 p x)) := keep3 m (Below p) x.
  Definition CarrierChoice3 (m : M3) p : Type0 :=
    normalized_cell (local_unit3 p) (boundary3 m p) (c3 (Below p)) (R3 (Below p))
      (keep_boundary3 m p) (fun x y h => rc3 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition carrier_choice3_contr (m : M3) p : Contr (CarrierChoice3 m p) :=
    unique_carrier_cell (local_unit3 p) (boundary3 m p) (c3 (Below p)) (R3 (Below p))
      (functional3 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) (Below p))
      (keep_boundary3 m p) (fun x y h => rc3 pr le weak rank (Below p) (@paths@{Set} X) h).
  Definition CarrierModel4 : Type0 := {m : M3 & forall p, rank p = 3%nat -> CarrierChoice3 m p}.
  Definition carrier_models4 : Contr CarrierModel4.
  Proof.
    refine (@istrunc_sigma _ _ _ (carrier_models3 pr le weak rank ident tf tl tw dim T inside X solid) _).
    intro m. snapply contr_forall. intro p. snapply contr_forall. intro r.
    exact (carrier_choice3_contr m p).
  Defined.

  Definition read_env4 (m : CarrierModel4) U (e : Env4 U) : co4 U :=
    (read3 m.1 U e.1; fun p r u =>
      (m.2 p r).1 (env3_at pr le weak rank ident tf tl tw dim T inside X U e.1 p (u p (ident p)); re3 (include_faces pr le weak u) e.1; e.2 (p;r;u))).
  Definition keep_env4 (m : CarrierModel4) U (x : X)
    : R4 U (c4 U x) (read_env4 m U (ce4 U x)) :=
    (keep3 m.1 U x; fun p r u => (m.2 p r).2 x).
  Definition source_env4 (m : CarrierModel4) {U V : Reg} (j : forall p, U p -> V p)
    (e : Env4 V) : res4 pr le weak rank j (read_env4 m V e) = read_env4 m U (re4 j e) := idpath.

End Reading.


