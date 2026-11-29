(** The remaining ambient obligation at stage three can be tested on
    the actual cell inclusions.  Its consumer produces the checked
    fourth environment, including complete normalization. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierExtensionData3 Carriers.CarrierNaturality2
  Carriers.CarrierLayer4 Foundations.NormalizedMaps Foundations.NormalizedEvaluation3
  Foundations.NormalizedEqualizers Cochains.EqualizerInput Carriers.CarrierImageRegion3 Carriers.ExtensionData.Image4.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Definition ap_sigma_base {A B : Type} {P : A -> Type} (f : A -> B)
  {a b : A} {s : P a} {t : P b} (p : a = b) (q : transport P p s = t) :
  ap (fun z : sig P => f z.1) (path_sigma' P p q) = ap f p.
Proof. destruct p, q. reflexivity. Defined.

Section Carrier.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0).
  Local Notation Below := (proper_region pr).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation image := (CarrierImage tl T).
  Local Notation idx := (CarrierIndex3 le rank).
  Local Notation env1 := (CarrierEnv1 tf tl tw dim T X).
  Local Notation env3 := (CarrierEnv3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce3 := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re3 := (restrict_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation local3 := (local_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation make3 := (image_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation universal3 := (universal_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation pair3 := (make_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce4 := (const_env4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation right4 := (fourth_right pr le weak rank ident tf tl tw dim T inside X).
  Local Notation cell := (cell_image le ident tl T).
  Local Notation inside0 := (inside_image pr tl T inside).
  Local Definition res {U V : DecidableRegion tl} (j : region_inclusion U V) :=
    restrict_region_sections17 tf tl tw dim X j.

  Definition observe_env3_normalization U V
    (program : CarrierProgram3 pr le weak rank ident tl T inside U V)
    {B : Type0} (g : env1 U -> B) x :
    ap (fun e : env3 U => g e.1.1) ((pair3 U V program).2 x) = 1.
  Proof.
    unfold make_env3_pair, assemble_equalizer_chosen. cbn [pr2].
    rewrite ap_pp.
    refine (ap011 concat (ap_sigma_base (fun e => g e.1) _ _) _ @ _).
    - unfold assemble_equalizer. cbn [pr2].
      exact (ap_sigma_base (fun e => g e.1) _ _).
    - exact (concat_1p _ @ observe_env2_normalization pr le weak rank ident
        tf tl tw dim T inside X U V program.1 g x).
  Defined.

  Definition image3_observation U V (i : image U V) {B : Type0} (g : env1 U -> B) x :
    ap (fun e : env3 U => g e.1.1) ((make3 U V i).2 x) = 1.
  Proof.
    refine ((ap_compose (re3 i) (fun e : env3 U => g e.1.1)
      ((universal3 V).2 x))^ @ _).
    exact (observe_env3_normalization (carrier_image_region tl T V) V _
      (fun e => g (restrict_env1 tf tl tw dim T X i e)) x).
  Defined.

  Definition fourth_right_evaluation U V (i : image U V) (z : idx U) :
    compose_normalized (one V) (ce3 U) (ce3 (Below z.1)) (make3 U V i) (right4 U z)
      = pull_normalized (res (cell i z.2.2)) (one V) (ce3 (Below z.1)) (local3 z.1).
  Proof.
    apply (path_sigma' _ 1). apply path_forall. intro x.
    refine (ap (fun h => (local3 z.1).2 x @ h) _ @ concat_p1 _).
    exact (image3_observation U V i
      (fun e => (local3 z.1).1 (e z.1 (z.2.2 z.1 (ident z.1)))) x).
  Defined.

  Definition fourth_from_local_ambient U V (i : image U V)
    (ambient : forall z : idx U,
      make3 (Below z.1) V (compose_image tl T (cell i z.2.2) (inside0 z.1)) =
      pull_normalized (res (cell i z.2.2)) (one V) (ce3 (Below z.1)) (local3 z.1))
    : NormalizedMap (one V) (ce4 U).
  Proof.
    apply (assemble_fourth_image pr le weak rank ident tf tl tw dim T inside X U V i).
    intro z.
    refine (image_env3_source_pair pr le weak rank ident tf tl tw dim T inside X
      (include_faces pr le weak z.2.2) V i @ _).
    refine (ap (make3 (Below z.1) V) (path_ishprop _ _) @ _).
    exact (ambient z @ (fourth_right_evaluation U V i z)^).
  Defined.
End Carrier.


