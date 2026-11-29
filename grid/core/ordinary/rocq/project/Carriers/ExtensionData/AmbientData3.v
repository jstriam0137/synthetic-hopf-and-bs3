(** Ambient reindexing of the genuine third-stage maker reduced via the
    equivalence of the actual same assembler.  The lower path is the
    existing second-stage normalized ambient comparison. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierNaturality2 Carriers.CarrierExtensionData3
  Foundations.NormalizedMaps Foundations.NormalizedEqualizers Cochains.EqualizerAssemblyEquiv
  Cochains.EqualizerInput.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Carrier.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0).
  Context (U : C -> Type0) {V W : DecidableRegion tl} (j : region_inclusion V W).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation idx := (CarrierIndex2 le rank U).
  Local Notation Below := (proper_region pr).
  Local Notation ce2 := (const_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation E2 := (CarrierEnv2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation local2 := (local_env2_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce3 := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation L := (env3_left pr le weak rank ident tf tl tw dim T inside X U).
  Local Notation R := (env3_right pr le weak rank ident tf tl tw dim T inside X U).
  Local Notation pair := (make_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation pack := (make_env3_packet pr le weak rank ident tf tl tw dim T inside X).
  Local Notation P3 := (CarrierProgram3 pr le weak rank ident tl T inside).
  Local Notation mp := (map_program3 pr le weak rank ident tl T inside).
  Local Notation res := (restrict_region_sections17 tf tl tw dim X j).
  Local Notation boxes := (fun z : idx => E2 (Below z.1)).
  Local Notation constants := (fun z : idx => ce2 (Below z.1)).
  Local Notation narrowed p := (pull_equalizer_packet (ce2 U) boxes constants L R
    res (one W) (pack U V p)).

  Definition third_ambient_packet_equiv (p : P3 U V) :
    (narrowed p = pack U W (mp j p)) <~>
    (pull_normalized res (one W) (ce3 U) (pair U V p) = pair U W (mp j p)).
  Proof.
    pose (e := assemble_equalizer_chosen_equiv (one W) (ce2 U) boxes constants L R
      (fun x (z : idx) => (local2 z.1).2 x) (fun x z => (concat_1p ((local2 z.1).2 x))^)).
    refine (equiv_concat_l _ _ oE equiv_ap e _ _).
    exact ((pull_assembled_equalizer (ce2 U) boxes constants L R
      (fun x (z : idx) => (local2 z.1).2 x) (fun x z => (concat_1p ((local2 z.1).2 x))^)
      res (one W) (pack U V p))^).
  Defined.

  Definition third_ambient_lower (p : P3 U V) : (narrowed p).1 = (pack U W (mp j p)).1 :=
    make_env2_ambient_pair pr le weak rank ident tf tl tw dim T inside X U j p.1.

  Definition third_ambient_from_edges (p : P3 U V)
    (compare : forall z : idx,
      transport (fun b => compose_normalized (one W) (ce2 U) (constants z) b (L z) =
        compose_normalized (one W) (ce2 U) (constants z) b (R z))
        (third_ambient_lower p) ((narrowed p).2 z) = (pack U W (mp j p)).2 z) :
    pull_normalized res (one W) (ce3 U) (pair U V p) = pair U W (mp j p).
  Proof.
    apply (third_ambient_packet_equiv p).
    apply (path_sigma' _ (third_ambient_lower p)). apply path_forall. intro z.
    exact (transport_forall_constant _ _ _ @ compare z).
  Defined.
End Carrier.
