(** Projection and source restriction of the actual normalized third-stage
    reader, keeping the model and program abstract during conversion. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.SectionRestriction
  Cochains.RegionCovers Carriers.CarrierRestrictionData2 Carriers.CarrierRestrictionData3
  Carriers.CarrierExtensionData2 Carriers.CarrierExtensionData3 Carriers.CarrierNaturality2
  Carriers.CarrierEvaluation2 Carriers.CarrierEvaluation3 Foundations.NormalizedEvaluation3.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Prefix.
  Context `{Funext} {C D : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat)
    (ident : forall p, le p p) (tf tl : D -> D -> Type0)
    (tw : forall p q, tf p q -> tl p q) (dim : D -> nat)
    (T : C -> DecidableRegion tl)
    (inc : forall q p, pr q p -> region_inclusion (T q) (T p)) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D tf tl tw dim (region_member (T p)) X)).
  Local Notation R3 := (carrier_read3 pr le weak rank ident tf tl tw dim T inc X solid).
  Local Notation R2 := (carrier_read2 pr le weak rank ident tf tl tw dim T inc X solid).
  Local Notation make2 := (make_env2 pr le weak rank ident tf tl tw dim T inc X).
  Local Notation e2 := (read_env2 pr le weak rank ident tf tl tw dim T inc X solid).
  Local Notation p3 := (CarrierProgram3 pr le weak rank ident tl T inc).
  Local Notation p2 := (CarrierProgram2 pr le weak rank ident tl T inc).
  Local Notation model3 := (CarrierModel3 pr le weak rank ident tf tl tw dim T inc X solid).
  Local Notation model2 := (CarrierModel2 pr le weak rank ident tf tl tw dim T inc X solid).
  Local Notation models := (carrier_models3 pr le weak rank ident tf tl tw dim T inc X solid).
  Local Notation canon := (canonical_program3 pr le weak rank ident tl T inc).
  Local Notation reader := (canonical_ordinary_reader3 pr le weak rank ident tf tl tw dim T inc X solid).
  Local Notation rp := (restrict_program2 pr le weak rank ident tl T inc).
  Local Notation sec := (region_sections17 tf tl tw dim X).
  Local Opaque make_env2 read_env2.
  Definition carrier_read_prefix3 (m : model3) U V (g : p3 U V) (s : sec V) :
    (R3 m U V g s).1 = R2 m.1 U V g.1 s := idpath.
  Local Opaque carrier_models3 canonical_program3.
  Definition carrier_canonical_prefix3 U V image (s : sec V) :
    ((reader U V image).1 s).1 = R2 (@center _ models).1 U V (canon U V image).1 s :=
    carrier_read_prefix3 (@center _ models) U V (canon U V image) s.
  Definition carrier_restricted_read2 (m : model2) {U V : C -> Type0}
    (j : forall p, U p -> V p) W (g : p2 V W) (s : sec W) :
    res2 pr le weak rank j (R2 m V W g s) = R2 m U W (rp j g) s :=
    source_env2 pr le weak rank ident tf tl tw dim T inc X solid m j (make2 V W g s) @
    ap (e2 m U) (make_env2_source pr le weak rank ident tf tl tw dim T inc X j W g s).
  Definition carrier_axis_prefix2 {U V : C -> Type0} (j : forall p, U p -> V p)
    W image (g : p2 U W) (s : sec W) :
    res2 pr le weak rank j (((reader V W image).1 s).1) = R2 (@center _ models).1 U W g s :=
    ap (res2 pr le weak rank j) (carrier_canonical_prefix3 V W image s) @
    carrier_restricted_read2 (@center _ models).1 j W (canon V W image).1 s @
    ap (fun k => R2 (@center _ models).1 U W k s) (path_ishprop _ g).
End Prefix.
