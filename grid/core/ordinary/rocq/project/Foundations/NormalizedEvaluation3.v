(** A canonical normalized third-stage reader and source naturality of
    its entire normalization path. The image programs are constructed. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierExtensionData3 Carriers.CarrierEvaluation3
  Foundations.NormalizedMaps Cochains.RelationPaths.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Reader.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D tf tl tw dim (region_member (T p)) X)).
  Local Notation Reg := (C -> Type0).
  Local Notation co U := (cochain3 pr le weak rank U X : Type0).
  Local Notation c U := (@const3 C pr le weak rank U X).
  Local Notation R U := (rel3 pr le weak rank U (@paths@{Set} X)).
  Local Notation refl U := (reflexive3 pr le weak rank (A:=X) U).
  Local Notation funrel U := (functional3 pr le weak rank (@paths@{Set} X)
    (fun x => contr_basedpaths x) U).
  Local Notation Env := (CarrierEnv3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re := (restrict_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation Model := (CarrierModel3 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation models := (carrier_models3 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation read := (read_env3 pr le weak rank ident tf tl tw dim T inside X solid).
  Local Notation keep := (keep_env3 pr le weak rank ident tf tl tw dim T inside X solid).

  Definition decode_cochain3 U (s t : co U) (h : R U s t) : s = t :=
    decode_relation (R U) (funrel U) (refl U s) h.
  Definition decode_cochain3_restrict {U V : Reg} (j : forall p, U p -> V p)
    (s t : co V) (h : R V s t)
    : ap (res3 pr le weak rank j) (decode_cochain3 V s t h) =
      decode_cochain3 U (res3 pr le weak rank j s) (res3 pr le weak rank j t)
        (@rr3 C pr le weak rank X X U V j (@paths@{Set} X) s t h).
  Proof.
    exact (decode_relation_natural (res3 pr le weak rank j) (R V) (R U)
      (funrel V) (funrel U) (fun s t => @rr3 C pr le weak rank X X U V j (@paths@{Set} X) s t)
      (refl V s) h).
  Defined.

  Definition read_env3_pair (m : Model) U : NormalizedMap (ce U) (c U) :=
    (read m U; fun x => decode_cochain3 U (c U x) (read m U (ce U x)) (keep m U x)).
  Definition cochain_restrict_pair3 {U V : Reg} (j : forall p, U p -> V p)
    : NormalizedMap (c V) (c U) := (res3 pr le weak rank j; fun _ => idpath).
  Definition environment_restrict_pair3 {U V : Reg} (j : forall p, U p -> V p)
    : NormalizedMap (ce V) (ce U) := (re j; fun _ => idpath).

  Definition read_env3_source_pair (m : Model) {U V : Reg} (j : forall p, U p -> V p)
    : compose_normalized (ce V) (c V) (c U) (read_env3_pair m V) (cochain_restrict_pair3 j)
      = compose_normalized (ce V) (ce U) (c U) (environment_restrict_pair3 j) (read_env3_pair m U).
  Proof.
    apply (path_sigma' _ 1). apply path_forall. intro x.
    refine (concat_1p _ @ _ @ (concat_p1 _)^).
    exact (decode_cochain3_restrict j (c V x) (read m V (ce V x)) (keep m V x)).
  Defined.

  Definition compare_readers3 (m n : Model) U : read_env3_pair m U = read_env3_pair n U :=
    ap (fun k => read_env3_pair k U) (@path_contr _ models m n).

  Definition canonical_ordinary_reader3 U V (image : CarrierImage tl T U V)
    : NormalizedMap (@const17 D tf tl tw dim (region_member V) X) (c U) :=
    compose_normalized (@const17 D tf tl tw dim (region_member V) X) (ce U) (c U)
      (make_env3_pair pr le weak rank ident tf tl tw dim T inside X U V
        (canonical_program3 pr le weak rank ident tl T inside U V image))
      (read_env3_pair (@center _ models) U).
End Reader.


