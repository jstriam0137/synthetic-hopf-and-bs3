From SyntheticHopf Require Export Carriers.PrincipalSection8.
From SyntheticHopf Require Import Carriers.CollageBase Carriers.Collage15 Carriers.CollageCanonical3
  Cochains.RelationPaths Cochains.GradedSections Cochains.CochainMatching Cochains.SourceComparison8.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Principal.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0) (weak : forall p q, pr p q -> le p q)
    (rank : C -> nat) (hp : forall p q, IsHProp (le p q)) (dec : forall p q, Decidable (le p q))
    (trans : forall p q r, le p q -> le q r -> le p r) (X : Type0).
  Local Notation box := (native_principal le hp dec trans).
  Local Notation G := (collage_native_geometry pr le weak rank box).
  Local Notation below := (proper_region pr).
  Local Notation cert := (certificate le).
  Local Notation face u := (include_faces pr le weak u).
  Local Notation weakp p := (fun q => weak q p).
  Local Notation Reg := (C -> Type0).
  Local Notation Amb := (DecidableRegion le).
  Context (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p).
  Local Notation co := (cochain8 pr le weak rank U X).
  Local Notation R := (rel8 pr le weak rank U (@paths@{Set} X)).
  Local Notation decoder := (principal_decode8 pr le weak rank hp dec trans X U V j).
  Definition principal_path8 {s t : co} (r : R s t) : s = t :=
    decode_relation R (functional8 pr le weak rank (@paths@{Set} X) (fun x => contr_basedpaths x) U)
      (reflexive8 pr le weak rank U s) r.
  Definition principal_readback8 (s : co) (e : collage8 G X U V)
    (link : shadow_lift8 G X U V s = collage_shadow8 G X U V e) :
    s = res8 pr le weak rank j (collage_target8 G X U V e).1.1.1.1.1.1.1.1.1 :=
    (principal_path8 (principal_section8 pr le weak rank hp dec trans X U V j s))^ @
    ap decoder link @
    principal_path8 (principal_relation8 pr le weak rank hp dec trans X U V j e).
End Principal.
