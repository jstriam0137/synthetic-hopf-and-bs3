(** Third carrier-program layer. All program equalities are ordinary
    hProp paths; actual section environments remain untruncated. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.RegionCovers Carriers.CarrierRestrictionData2.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Programs.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tl : D -> D -> Type0)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)).
  Local Notation Reg := (C -> Type0).
  Local Notation Ambient := (DecidableRegion tl).
  Local Notation Below := (proper_region pr).
  Local Notation Cert := (certificate le).
  Local Notation P2 := (CarrierProgram2 pr le weak rank ident tl T inside).
  Local Notation rp2 := (restrict_program2 pr le weak rank ident tl T inside).
  Local Notation mp2 := (map_program2 pr le weak rank ident tl T inside).
  Local Notation canonical2 := (canonical_program2 pr le weak rank ident tl T inside).
  Definition local_program2 p := canonical2 (Below p) (T p) (inside_image pr tl T inside p).

  Definition CarrierLayer3 U V (lower : P2 U V) :=
    forall p, rank p = 2%nat -> forall u : Cert U p,
      rp2 (include_faces pr le weak u) lower =
      mp2 (cell_image le ident tl T lower.1 u) (local_program2 p).
  Definition CarrierProgram3 (U : Reg) (V : Ambient) :=
    {lower : P2 U V & CarrierLayer3 U V lower}.

  Global Instance carrier_layer3_hprop U V (lower : P2 U V)
    : IsHProp (CarrierLayer3 U V lower).
  Proof. unfold CarrierLayer3. exact _. Defined.
  Global Instance carrier_program3_hprop U V : IsHProp (CarrierProgram3 U V).
  Proof. unfold CarrierProgram3. exact _. Defined.

  Definition canonical_program3 U V (image : CarrierImage tl T U V) : CarrierProgram3 U V :=
    (canonical2 U V image; fun p r u => path_ishprop _ _).

  Definition restrict_program3 {U V : Reg} {W : Ambient}
    (j : forall p, U p -> V p) (program : CarrierProgram3 V W) : CarrierProgram3 U W :=
    (rp2 j program.1; fun p r u => program.2 p r (map_certificate le j u)).

  Definition map_program3 {U : Reg} {V W : Ambient}
    (j : region_inclusion V W) (program : CarrierProgram3 U V) : CarrierProgram3 U W :=
    (mp2 j program.1; fun p r u => path_ishprop _ _).
End Programs.

