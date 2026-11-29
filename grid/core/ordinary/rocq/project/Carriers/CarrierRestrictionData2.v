(** Combinatorial programs for the first two carrier-environment layers.
    The image/program spaces are hProps; section environments are not. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.RegionCovers Cochains.RestrictionCoherence.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Programs.
  Context {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tl : D -> D -> Type0)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)).
  Local Notation Reg := (C -> Type0).
  Local Notation Ambient := (DecidableRegion tl).
  Local Notation Below := (proper_region pr).
  Local Notation Cert := (certificate le).

  Definition CarrierImage (U : Reg) (V : Ambient) :=
    forall p, U p -> region_inclusion (T p) V.
  Definition restrict_image {U V : Reg} {W : Ambient}
    (j : forall p, U p -> V p) (image : CarrierImage V W) : CarrierImage U W :=
    fun p u => image p (j p u).
  Definition compose_image {U : Reg} {V W : Ambient}
    (j : region_inclusion V W) (image : CarrierImage U V) : CarrierImage U W :=
    fun p u d v => j d (image p u d v).
  Definition direct_image {U : Reg} {V : Ambient} (image : CarrierImage U V)
    {p : C} (u : Cert U p) : CarrierImage (Below p) V :=
    fun q h => image q (u q (weak q p h)).
  Definition cell_image {U : Reg} {V : Ambient} (image : CarrierImage U V)
    {p : C} (u : Cert U p) : region_inclusion (T p) V := image p (u p (ident p)).
  Definition inside_image p : CarrierImage (Below p) (T p) := fun q h => inside q p h.

  Global Instance carrier_image_hprop `{Funext} (U : Reg) (V : Ambient)
    : IsHProp (CarrierImage U V).
  Proof. unfold CarrierImage, region_inclusion, predicate_inclusion. exact _. Defined.

  Definition CarrierLayer2 (U : Reg) (V : Ambient) (image : CarrierImage U V) :=
    forall p, rank p = 1%nat -> forall u : Cert U p,
      direct_image image u = compose_image (cell_image image u) (inside_image p).
  Definition CarrierProgram2 (U : Reg) (V : Ambient) :=
    {image : CarrierImage U V & CarrierLayer2 U V image}.

  Global Instance carrier_layer2_hprop `{Funext} U V (image : CarrierImage U V)
    : IsHProp (CarrierLayer2 U V image).
  Proof. unfold CarrierLayer2. exact _. Defined.
  Global Instance carrier_program2_hprop `{Funext} U V : IsHProp (CarrierProgram2 U V).
  Proof. unfold CarrierProgram2. exact _. Defined.

  Definition canonical_program2 `{Funext} U V (image : CarrierImage U V)
    : CarrierProgram2 U V := (image; fun p r u => path_ishprop _ _).

  Definition restrict_program2 {U V : Reg} {W : Ambient}
    (j : forall p, U p -> V p) (program : CarrierProgram2 V W) : CarrierProgram2 U W :=
    (restrict_image j program.1; fun p r u => program.2 p r (map_certificate le j u)).
  Definition map_program2 {U : Reg} {V W : Ambient}
    (j : region_inclusion V W) (program : CarrierProgram2 U V) : CarrierProgram2 U W :=
    (compose_image j program.1; fun p r u => ap (compose_image j) (program.2 p r u)).
End Programs.

