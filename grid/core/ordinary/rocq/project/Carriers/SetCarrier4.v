(** Ambient naturality through three and a canonical fourth global
    environment for set-valued coefficients.  Sets are transferred along
    the actual local unit equivalences.  No truncation of X is performed. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierNaturality2 Carriers.CarrierExtensionData3
  Carriers.CarrierLayer4 Foundations.NormalizedMaps Foundations.NormalizedPaths Foundations.NormalizedEqualizers
  Cochains.EqualizerInput Carriers.CarrierImageRegion3 Carriers.ExtensionData.Image4 Carriers.ExtensionData.Ambient4
  Carriers.ExtensionData.AmbientData3.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Definition normalized_into_hset `{Funext} {X S B : Type} (u : X -> S) (c : X -> B)
  {setB : IsHSet B} : IsHSet (NormalizedMap u c).
Proof. unfold NormalizedMap. exact _. Defined.

Definition normalized_hset_path `{Funext} {X S B : Type} (u : X -> S) (c : X -> B)
  {setB : IsHSet B} (f g : NormalizedMap u c) (values : f.1 == g.1) : f = g.
Proof. apply (path_normalized_map u c f g values). intro x. apply path_ishprop. Defined.

Section Carrier.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0)
    (setX : IsHSet X)
    (solid : forall p, IsEquiv (@const17 D tf tl tw dim (region_member (T p)) X)).
  Local Existing Instance setX.
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation Below := (proper_region pr).
  Local Notation image := (CarrierImage tl T).
  Local Notation E1 := (CarrierEnv1 tf tl tw dim T X).
  Local Notation E2 := (CarrierEnv2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation E3 := (CarrierEnv3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce2 := (const_env2 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce3 := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce4 := (const_env4 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation local3 := (local_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation make3 := (image_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation pair := (make_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation prog := (CarrierProgram3 pr le weak rank ident tl T inside).
  Local Notation mp := (map_program3 pr le weak rank ident tl T inside).
  Local Notation canon := (canonical_program3 pr le weak rank ident tl T inside).
  Local Notation inside0 := (inside_image pr tl T inside).
  Local Definition res {U V : DecidableRegion tl} (j : region_inclusion U V) :=
    restrict_region_sections17 tf tl tw dim X j.

  Local Instance cell_room_hset p : IsHSet (region_sections17 tf tl tw dim X (T p)) :=
    istrunc_equiv_istrunc X (Build_Equiv _ _ (one (T p)) (solid p)).
  Local Instance cell_env1_hset U : IsHSet (E1 U).
  Proof. unfold CarrierEnv1. exact _. Defined.
  Local Instance cell_env2_hset U : IsHSet (E2 U).
  Proof. unfold CarrierEnv2. exact _. Defined.
  Local Instance cell_env3_hset U : IsHSet (E3 U).
  Proof. unfold CarrierEnv3, NormalizedEqualizer. exact _. Defined.

  Definition third_hset_ambient U {V W} (j : region_inclusion V W) (p : prog U V) :
    pull_normalized (res j) (one W) (ce3 U) (pair U V p) = pair U W (mp j p).
  Proof.
    apply (third_ambient_from_edges pr le weak rank ident tf tl tw dim T inside X U j p).
    intro z. apply path_ishprop.
  Defined.

  Definition third_hset_image_agrees U V (p : prog U V) :
    make3 U V p.1.1 = pair U V p.
  Proof.
    apply (normalized_hset_path (one V) (ce3 U)).
    exact (image_env3_value pr le weak rank ident tf tl tw dim T inside X U V p).
  Defined.

  Definition third_hset_cell_ambient p {V} (j : region_inclusion (T p) V) :
    make3 (Below p) V (compose_image tl T j (inside0 p))
      = pull_normalized (res j) (one V) (ce3 (Below p)) (local3 p).
  Proof.
    pose (local := canon (Below p) (T p) (inside0 p)).
    exact (third_hset_image_agrees (Below p) V (mp j local)
      @ (third_hset_ambient (Below p) j local)^).
  Defined.

  Definition fourth_hset_image U V (i : image U V) : NormalizedMap (one V) (ce4 U) :=
    fourth_from_local_ambient pr le weak rank ident tf tl tw dim T inside X U V i
      (fun z => third_hset_cell_ambient z.1 (cell_image le ident tl T i z.2.2)).
End Carrier.

Definition carrier_sphere_zero_hset : IsHSet (Sphere 0) :=
  istrunc_equiv_istrunc Bool (equiv_S0_Bool^-1).



