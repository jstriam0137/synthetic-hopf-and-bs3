(** The existing full fifteen-layer collage is a genuine reader span.
    In particular, the room used by composition/refinement arguments is
    the entire original collage, not an identity span on its final map.

    The source-restriction theorem explicitly compares readouts dropped
    from source height fifteen to height ten.  Its room remains the full
    collage15 and its target remains the full cochain17.  Height ten
    retains every source matching history for the actual triple-boundary
    source, whose dimension is at most nine; no general source-height15
    restriction theorem is asserted here. *)

From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Carriers.CollageValue15
  Carriers.CollageBase Carriers.Collage15 Carriers.CollageInversion15
  Carriers.CarrierRestrictionData2 Cochains.SourceComparison15
  Cochains.GradedSections Cochains.Regions Carriers.OctonionCarrierCore.
Require Import QuaternionicProjectiveStage2.AssociatorComparisonSpans.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.

Section CollageSpan.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Context (ident : forall p, coll_le G p p).
  Context (inside : forall q p, coll_pr G q p ->
    region_inclusion (coll_target G q) (coll_target G p)).
  Context (solid : forall p, IsEquiv@{Set Set}
    (collage_const0@{Set Set Set Set Set Set Set Set Set Set Set}
      G X (proper_region@{Set Set Set Set} (coll_pr G) p) (coll_target G p))).
  Context (U : C -> Type0) (V : DecidableRegion (coll_tl G)).
  Context (image : CarrierImage (coll_tl G) (coll_target G) U V).

  Local Notation input :=
    (Build_Equiv@{Set Set} _ _
      (collage_target15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}
        G X U V)
      (collage_target_equiv15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}
        G X solid U V)).
  Local Notation output :=
    (Build_Equiv@{Set Set} _ _
      (shadow_lift15@{Set Set Set Set Set Set} G X U V)
      (shadow_lift_equiv15@{Set Set Set Set Set Set} G X ident inside U V image)).

  Definition collage_reader_span15
    : SectionReaderSpan
      (collage0@{Set Set Set Set Set Set Set Set Set Set Set} G X U V)
      (cochain15@{Set Set Set Set Set} (coll_pr G) (coll_le G)
        (coll_weak G) (coll_rank G) U X).
  Proof.
    refine {| reader_room := _; reader_input := input; reader_output := _ |}.
    exact (output^-1 o
      collage_shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}
        G X U V).
  Defined.

  Definition collage_reader_span_agrees
    : span_reader collage_reader_span15
      = collage_value15 G X ident inside solid U V image
    := idpath.

  Definition collage_reader_span10
    : SectionReaderSpan
      (collage0@{Set Set Set Set Set Set Set Set Set Set Set} G X U V)
      (cochain10@{Set Set Set Set Set Set Set Set Set Set Set} (coll_pr G) (coll_le G)
        (coll_weak G) (coll_rank G) U X).
  Proof.
    refine {| reader_room := reader_room collage_reader_span15;
      reader_input := reader_input collage_reader_span15;
      reader_output := _ |}.
    exact (fun c => (reader_output collage_reader_span15 c).1.1.1.1.1).
  Defined.

  Definition collage_reader_span10_agrees
    : span_reader collage_reader_span10 =
      (fun s : cochain15@{Set Set Set Set Set} (coll_pr G) (coll_le G)
          (coll_weak G) (coll_rank G) U X => s.1.1.1.1.1)
      o collage_value15 G X ident inside solid U V image
    := idpath.
End CollageSpan.

Section SourceRestriction10.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Context (ident : forall p, coll_le G p p).
  Context (inside : forall q p, coll_pr G q p ->
    region_inclusion (coll_target G q) (coll_target G p)).
  Context (solid : forall p, IsEquiv@{Set Set}
    (collage_const0@{Set Set Set Set Set Set Set Set Set Set Set}
      G X (proper_region@{Set Set Set Set} (coll_pr G) p) (coll_target G p))).
  Context {U W : C -> Type0} (j : forall p, U p -> W p).
  Context (V : DecidableRegion (coll_tl G)).
  Context (image : CarrierImage (coll_tl G) (coll_target G) W V).

  Local Definition restricted_image
    : CarrierImage (coll_tl G) (coll_target G) U V
    := fun p u => image p (j p u).
  Local Notation idV := (fun (p : D) (v : region_member V p) => v).
  Local Notation source_res :=
    (res10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set} (coll_pr G) (coll_le G) (coll_weak G) (coll_rank G) j).
  Local Notation spanW :=
    (collage_reader_span10 G X ident inside solid W V image).
  Local Notation spanU :=
    (collage_reader_span10 G X ident inside solid U V restricted_image).

Definition collage_lift_restriction10 (s : cochain10@{Set Set Set Set Set Set Set Set Set Set Set} (coll_pr G) (coll_le G) (coll_weak G) (coll_rank G) W X) :
 shadow_lift10@{Set} G X U V (source_res s) =
 shadow_res10@{Set Set Set Set Set Set Set Set Set Set} G X j idV (shadow_lift10@{Set} G X W V s)  .
Proof. reflexivity. Qed.
Definition collage_shadow_restriction10 (c : collage10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X W V) :
 collage_shadow10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V (collage_res10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X j idV c) =
 shadow_res10@{Set Set Set Set Set Set Set Set Set Set} G X j idV (collage_shadow10@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X W V c)  .
Proof. reflexivity. Qed.

  Definition collage_reader_source_naturality10
    : span_reader spanU o collage_res0@{Set Set Set Set Set Set Set Set Set Set Set} G X j idV
      == source_res o span_reader spanW.
  Proof.
    refine (span_reader_naturality spanW spanU
      (collage_res0@{Set Set Set Set Set Set Set Set Set Set Set} G X j idV) source_res
      (collage_res15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X j idV) _ _).
    - intro c; reflexivity.
    - intro c.
      apply (equiv_inj (Build_Equiv@{Set Set} _ _ (shadow_lift10@{Set} G X U V)
        (shadow_lift_equiv10@{Set} G X ident inside U V restricted_image))).
      refine (ap (fun t : shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V => t.1.1.1.1.1)
        (eisretr (Build_Equiv@{Set Set} _ _ (shadow_lift15@{Set Set Set Set Set Set} G X U V)
          (shadow_lift_equiv15@{Set Set Set Set Set Set} G X ident inside U V restricted_image))
          (collage_shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V
            (collage_res15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X j idV c))) @ _).
      refine (collage_shadow_restriction10 c.1.1.1.1.1 @ _).
      refine ((ap (shadow_res10@{Set Set Set Set Set Set Set Set Set Set} G X j idV)
        (ap (fun t : shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X W V => t.1.1.1.1.1)
          (eisretr (Build_Equiv@{Set Set} _ _ (shadow_lift15@{Set Set Set Set Set Set} G X W V)
            (shadow_lift_equiv15@{Set Set Set Set Set Set} G X ident inside W V image))
            (collage_shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X W V c))))^ @ _).
      exact (collage_lift_restriction10 (reader_output spanW c))^.
  Qed.
End SourceRestriction10.

Print Assumptions collage_reader_span_agrees.
Print Assumptions collage_reader_span10_agrees.
Print Assumptions collage_reader_source_naturality10.
