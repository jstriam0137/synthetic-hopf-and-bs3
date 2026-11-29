(** A genuine third environment layer. Its matching paths are assembled
    from paths of complete normalized maps, not just their point values. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierNaturality2 Foundations.NormalizedMaps
  Foundations.NormalizedEqualizers.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Environments.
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
  Local Notation P2 := (CarrierProgram2 pr le weak rank ident tl T inside).
  Local Notation P3 := (CarrierProgram3 pr le weak rank ident tl T inside).
  Local Notation Env2 := (CarrierEnv2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce2 := (const_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re2 := (restrict_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation pair2 := (make_env2_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation local2 := (local_env2_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation localp2 := (local_program2 pr le weak rank ident tl T inside).
  Local Notation rp2 := (restrict_program2 pr le weak rank ident tl T inside).
  Local Notation mp2 := (map_program2 pr le weak rank ident tl T inside).
  Local Definition res {U V : Ambient} (j : region_inclusion U V) : Sec V -> Sec U :=
    restrict_region_sections17 tf tl tw dim X j.

  Definition CarrierIndex2 U := {p : C & {_ : rank p = 2%nat & certificate le U p}}.
  Definition env3_left U (z : CarrierIndex2 U) : NormalizedMap (ce2 U) (ce2 (Below z.1)) :=
    restrict_env2_pair pr le weak rank ident tf tl tw dim T inside X
      (include_faces pr le weak z.2.2).
  Definition env3_right U (z : CarrierIndex2 U) : NormalizedMap (ce2 U) (ce2 (Below z.1)) :=
    (fun e : Env2 U => (local2 z.1).1 (e.1 z.1 (z.2.2 z.1 (ident z.1))); (local2 z.1).2).

  Definition CarrierEnv3 (U : Reg) : Type0 :=
    NormalizedEqualizer (ce2 U) (fun z : CarrierIndex2 U => Env2 (Below z.1))
      (fun z => ce2 (Below z.1)) (env3_left U) (env3_right U).
  Definition const_env3 U (x : X) : CarrierEnv3 U :=
    (ce2 U x; fun z => (local2 z.1).2 x).
  Definition restrict_env3 {U V : Reg} (j : forall p, U p -> V p) (e : CarrierEnv3 V)
    : CarrierEnv3 U :=
    (re2 j e.1; fun z : CarrierIndex2 U =>
      e.2 ((z.1; z.2.1; map_certificate le j z.2.2) : CarrierIndex2 V)).

  Definition observe_env2_normalization U V (program : P2 U V) {B : Type0}
    (observe : CarrierEnv1 tf tl tw dim T X U -> B) (x : X)
    : ap (fun e => observe e.1) ((pair2 U V program).2 x) = 1.
  Proof.
    unfold make_env2_pair, make_env2_constant. cbn [pr2].
    refine (ap_path_sigma_1p (fun e _ => observe e) _ _ @ _).
    apply ap_const.
  Defined.

  Definition env3_right_composition U V (program : P2 U V) (z : CarrierIndex2 U)
    : compose_normalized (one V) (ce2 U) (ce2 (Below z.1)) (pair2 U V program) (env3_right U z)
      = (fun s => (local2 z.1).1 (res (cell_image le ident tl T program.1 z.2.2) s);
           (local2 z.1).2) :> NormalizedMap (one V) (ce2 (Below z.1)).
  Proof.
    apply (path_sigma' _ 1). apply path_forall. intro x.
    refine (ap (fun q => (local2 z.1).2 x @ q) _ @ concat_p1 _).
    exact (observe_env2_normalization U V program
      (fun e => (local2 z.1).1 (e z.1 (z.2.2 z.1 (ident z.1)))) x).
  Defined.

  Definition make_env3_packet U V (program : P3 U V)
    : EqualizerPacket (one V) (ce2 U) (fun z : CarrierIndex2 U => Env2 (Below z.1))
        (fun z => ce2 (Below z.1)) (env3_left U) (env3_right U).
  Proof.
    exists (pair2 U V program.1). intro z.
    refine (make_env2_source_pair pr le weak rank ident tf tl tw dim T inside X
      (include_faces pr le weak z.2.2) V program.1 @ _).
    refine (ap (pair2 (Below z.1) V) (program.2 z.1 z.2.1 z.2.2) @ _).
    refine ((make_env2_ambient_pair pr le weak rank ident tf tl tw dim T inside X
      (Below z.1) (cell_image le ident tl T program.1.1 z.2.2) (localp2 z.1))^ @ _).
    exact (env3_right_composition U V program.1 z)^.
  Defined.

  Definition make_env3_pair U V (program : P3 U V)
    : NormalizedMap (one V) (const_env3 U) :=
    assemble_equalizer_chosen (one V) (ce2 U) (fun z : CarrierIndex2 U => Env2 (Below z.1))
      (fun z => ce2 (Below z.1)) (env3_left U) (env3_right U)
      (fun x z => (local2 z.1).2 x)
      (fun x z => (concat_1p ((local2 z.1).2 x))^)
      (make_env3_packet U V program).
  Definition make_env3 U V (program : P3 U V) := (make_env3_pair U V program).1.
  Definition local_env3_pair p : NormalizedMap (one (T p)) (const_env3 (Below p)) :=
    make_env3_pair (Below p) (T p)
      (canonical_program3 pr le weak rank ident tl T inside (Below p) (T p)
        (inside_image pr tl T inside p)).
End Environments.

