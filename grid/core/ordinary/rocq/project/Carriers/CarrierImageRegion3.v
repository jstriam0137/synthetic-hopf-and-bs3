(** A carrier image U -> V is exactly a source map into the region of
    cells whose target boxes lie in V.  Build the third environment on
    that region once and pull it back, including its normalization path. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierExtensionData3 Carriers.CarrierEvaluation3
  Foundations.NormalizedMaps Foundations.NormalizedEvaluation3 Carriers.CarrierNaturality3.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section ImageRegion.
  Context {C D : Type0} (tl : D -> D -> Type0) (T : C -> DecidableRegion tl).
  Definition carrier_image_region (V : DecidableRegion tl) (p : C) : Type0 :=
    region_inclusion (T p) V.
  Definition carrier_image_universal (V : DecidableRegion tl)
    : CarrierImage tl T (carrier_image_region V) V := fun _ j => j.
End ImageRegion.

Section Carrier.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Ambient := (DecidableRegion tl).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation image := (CarrierImage tl T).
  Local Notation imgreg := (carrier_image_region tl T).
  Local Notation ce := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re := (restrict_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation pair := (make_env3_pair pr le weak rank ident tf tl tw dim T inside X).

  Definition universal_env3_pair V : NormalizedMap (one V) (ce (imgreg V)) :=
    pair (imgreg V) V (canonical_program3 pr le weak rank ident tl T inside
      (imgreg V) V (carrier_image_universal tl T V)).

  Definition image_env3_pair U V (i : image U V) : NormalizedMap (one V) (ce U) :=
    (fun s => re i ((universal_env3_pair V).1 s);
      fun x => ap (re i) ((universal_env3_pair V).2 x)).

  Definition image_env3_source_pair {U V : Reg} (j : forall p, U p -> V p)
    (W : Ambient) (i : image V W)
    : compose_normalized (one W) (ce V) (ce U) (image_env3_pair V W i)
        (environment_restrict_pair3 pr le weak rank ident tf tl tw dim T inside X j)
      = image_env3_pair U W (restrict_image tl T j i).
  Proof.
    apply (path_sigma' _ 1). apply path_forall. intro x.
    refine (concat_1p _ @ _).
    exact ((ap_compose (re i) (re j) ((universal_env3_pair W).2 x))^).
  Defined.
  (** All values agree with the original actual assembler, even on ambient
      rooms that have nontrivial homotopy. *)
  Definition image_env3_value U V (program : CarrierProgram3 pr le weak rank ident tl T inside U V)
    (s : region_sections17 tf tl tw dim X V) :
    (image_env3_pair U V program.1.1).1 s = (pair U V program).1 s.
  Proof.
    refine (make_env3_source pr le weak rank ident tf tl tw dim T inside X
      program.1.1 V _ s @ _).
    apply (ap (fun k => (pair U V k).1 s)).
    apply path_ishprop.
  Defined.

  (** At every *solid* local target the complete normalized maps agree.
      This lets the existing fourth reader keep its checked local domain. *)
  Definition image_env3_local_pair p (solid : IsEquiv (one (T p))) :
    image_env3_pair (proper_region pr p) (T p) (inside_image pr tl T inside p)
    = local_env3_pair pr le weak rank ident tf tl tw dim T inside X p.
  Proof.
    exact (compare_normalized (Build_Equiv _ _ _ solid) _ _ _).
  Defined.

End Carrier.



