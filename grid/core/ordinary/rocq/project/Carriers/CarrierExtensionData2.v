(** Actual carrier sections and their path-valued matching data. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Cochains.RestrictionCoherence Carriers.CarrierRestrictionData2 Foundations.NormalizedMaps.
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
  Local Notation Cert := (certificate le).
  Local Notation Image := (CarrierImage tl T).
  Local Notation Sec V := (region_sections17 tf tl tw dim X V : Type0).
  Local Notation one V := (@const17 D tf tl tw dim (region_member V) X).
  Local Definition res {U V : Ambient} (j : region_inclusion U V) : Sec V -> Sec U :=
    restrict_region_sections17 tf tl tw dim X j.
  Local Notation Program2 := (CarrierProgram2 pr le weak rank ident tl T inside).

  Definition CarrierEnv1 (U : Reg) := forall p, U p -> Sec (T p).
  Definition restrict_env1 {U V : Reg} (j : forall p, U p -> V p) (e : CarrierEnv1 V)
    : CarrierEnv1 U := fun p u => e p (j p u).
  Definition make_env1 (U : Reg) (V : Ambient) (image : Image U V) (s : Sec V)
    : CarrierEnv1 U := fun p u => res (image p u) s.
  Definition local_env1 p : Sec (T p) -> CarrierEnv1 (Below p) :=
    make_env1 (Below p) (T p) (inside_image pr tl T inside p).
  Definition const_env1 (U : Reg) (x : X) : CarrierEnv1 U := fun p u => one (T p) x.

  Definition make_env1_pair U V (image : Image U V)
    : NormalizedMap (one V) (const_env1 U) := (make_env1 U V image; fun _ => idpath).
  Definition local_env1_pair p : NormalizedMap (one (T p)) (const_env1 (Below p)) :=
    make_env1_pair (Below p) (T p) (inside_image pr tl T inside p).

  Definition CarrierEnv2 (U : Reg) :=
    {e : CarrierEnv1 U & forall p, rank p = 1%nat -> forall u : Cert U p,
      restrict_env1 (include_faces pr le weak u) e = local_env1 p (e p (u p (ident p)))}.

  Definition restrict_env2 {U V : Reg} (j : forall p, U p -> V p) (e : CarrierEnv2 V)
    : CarrierEnv2 U :=
    (restrict_env1 j e.1; fun p r u => e.2 p r (map_certificate le j u)).

  Definition make_env2 U V (program : Program2 U V) (s : Sec V) : CarrierEnv2 U :=
    (make_env1 U V program.1 s;
      fun p r u => ap (fun image => make_env1 (Below p) V image s) (program.2 p r u)).

  Definition const_env2 (U : Reg) (x : X) : CarrierEnv2 U :=
    (const_env1 U x; fun p r u => idpath).

  Definition make_env2_constant U V (program : Program2 U V) (x : X) :
    const_env2 U x = make_env2 U V program (one V x).
  Proof.
    apply (path_sigma' _ 1).
    apply path_forall. intro p. apply path_forall. intro r. apply path_forall. intro u.
    apply inverse. apply ap_const.
  Defined.

  Definition make_env2_pair U V (program : Program2 U V)
    : NormalizedMap (one V) (const_env2 U) :=
    (make_env2 U V program; make_env2_constant U V program).

  Definition local_env2_pair p : NormalizedMap (one (T p)) (const_env2 (Below p)) :=
    make_env2_pair (Below p) (T p)
      (canonical_program2 pr le weak rank ident tl T inside (Below p) (T p)
        (inside_image pr tl T inside p)).
End Environments.

