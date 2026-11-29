(** Assemble a fourth global environment on the checked fourth carrier.
    The boundary obligations are paths of normalized maps.  A solid
    ambient room supplies them, as does a region with no rank-three cell. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierExtensionData2
  Carriers.CarrierExtensionData3 Carriers.CarrierLayer4 Foundations.NormalizedMaps
  Foundations.NormalizedEqualizers Foundations.NormalizedEvaluation3 Carriers.CarrierImageRegion3.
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
  Local Notation Reg := (C -> Type0).
  Local Notation Ambient := (DecidableRegion tl).
  Local Notation Below := (proper_region pr).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation image := (CarrierImage tl T).
  Local Notation idx := (CarrierIndex3 le rank).
  Local Notation env3 := (CarrierEnv3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce3 := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re3 := (environment_restrict_pair3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation local3 := (local_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation make3 := (image_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce4 := (const_env4 pr le weak rank ident tf tl tw dim T inside X).

  Definition fourth_left U (z : idx U) : NormalizedMap (ce3 U) (ce3 (Below z.1)) :=
    re3 (include_faces pr le weak z.2.2).

  Definition fourth_right U (z : idx U) : NormalizedMap (ce3 U) (ce3 (Below z.1)) :=
    (fun e : env3 U => (local3 z.1).1 (e.1.1 z.1 (z.2.2 z.1 (ident z.1)));
      (local3 z.1).2).

  Definition fourth_boundaries U V (i : image U V) :=
    forall z : idx U,
      compose_normalized (one V) (ce3 U) (ce3 (Below z.1)) (make3 U V i) (fourth_left U z)
      = compose_normalized (one V) (ce3 U) (ce3 (Below z.1)) (make3 U V i) (fourth_right U z).

  Definition assemble_fourth_image U V (i : image U V) (faces : fourth_boundaries U V i)
    : NormalizedMap (one V) (ce4 U) :=
    assemble_equalizer_chosen (one V) (ce3 U)
      (fun z : idx U => env3 (Below z.1)) (fun z => ce3 (Below z.1))
      (fourth_left U) (fourth_right U)
      (fun x z => (local3 z.1).2 x) (fun x z => (concat_1p ((local3 z.1).2 x))^)
      (make3 U V i; faces).

  Definition solid_fourth_image U V (i : image U V) (solid : IsEquiv (one V))
    : NormalizedMap (one V) (ce4 U) :=
    assemble_fourth_image U V i (fun z => compare_normalized
      (Build_Equiv _ _ _ solid) (ce3 (Below z.1)) _ _).

  Definition shallow_fourth_image U V (i : image U V) (shallow : idx U -> Empty)
    : NormalizedMap (one V) (ce4 U) :=
    assemble_fourth_image U V i (fun z => Empty_rec (shallow z)).

End Carrier.


