(** Source naturality of values of the third actual environment.
    The full normalized unit square is a separate remaining obligation. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierNaturality2 Carriers.CarrierExtensionData3
  Foundations.NormalizedMaps Foundations.NormalizedPaths Foundations.NormalizedEqualizers.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Definition first_projection_vertical {A B : Type} {P : A -> Type}
  (g : A -> B) (a : A) {x y : P a} (p : x = y)
  : ap (fun z : sig P => g z.1) (path_sigma' P 1 p) = 1.
Proof. destruct p. reflexivity. Defined.

Section Naturality.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inside : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Ambient := (DecidableRegion tl).
  Local Notation Sec V := (region_sections17 tf tl tw dim X V : Type0).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Notation P3 := (CarrierProgram3 pr le weak rank ident tl T inside).
  Local Notation make3 := (make_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation pair3 := (make_env3_pair pr le weak rank ident tf tl tw dim T inside X).
  Local Notation ce3 := (const_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation re3 := (restrict_env3 pr le weak rank ident tf tl tw dim T inside X).
  Local Notation rp3 := (restrict_program3 pr le weak rank ident tl T inside).

  Definition make_env3_source {U V : Reg} (j : forall p, U p -> V p)
    (W : Ambient) (program : P3 V W) (s : Sec W)
    : re3 j (make3 V W program s) = make3 U W (rp3 j program) s.
  Proof.
    apply (path_sigma' _ 1). apply path_forall. intro z.
    change (ap (fun h => h.1 s)
      ((make_env3_packet pr le weak rank ident tf tl tw dim T inside X V W program).2
        (z.1; z.2.1; map_certificate le j z.2.2)) =
      ap (fun h => h.1 s)
      ((make_env3_packet pr le weak rank ident tf tl tw dim T inside X U W
        (rp3 j program)).2 z)).
    cbn [make_env3_packet restrict_program3].
    rewrite !ap_pp, !ap_V.
    unfold make_env2_source_pair, env3_right_composition.
    repeat match goal with
    | |- context [ap ?observe (path_sigma' ?P ?base ?q)] =>
        let e := constr:(first_projection_vertical (fun f => f s) _ q) in
        rewrite e
    end.
    reflexivity.
  Defined.
End Naturality.

