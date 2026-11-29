(** The forward function of the normalized two-zone reader. All
    inclusions used in the arithmetic operation are produced by the
    same finite carrier and its local solidity proof. *)
From HoTT Require Import Basics Types Spaces.Spheres.
From SyntheticHopf Require Import Carriers.CollageInversion15 Cochains.SourceComparison15 Carriers.CarrierRestrictionData2
  Carriers.OctonionCarrierCore Carriers.ArithmeticCollage Carriers.ArithmeticCarrier Geometry.ActiveGrid
  Geometry.SmallActiveCharts Algebra.FiniteAlgebra Cochains.RegionCovers.
From SyntheticHopf Require Import Cochains.ProjectionSetAgreement Carriers.ProjectedOnOriginal Cochains.SourceTrial Carriers.CollageValue15.
Unset Allow StrictProp.
Local Unset Universe Polymorphism.
Local Set Universe Minimization ToSet.

Section Value.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (ident : forall p, coll_le G p p)
    (inside : forall q p, coll_pr G q p -> region_inclusion (coll_target G q) (coll_target G p))
    (solid : forall p, IsEquiv@{Set Set} (collage_const0@{Set Set Set Set Set Set Set Set Set Set Set} G X (proper_region@{Set Set Set Set} (coll_pr G) p) (coll_target G p))).
  Context (U : C -> Type0) (V : DecidableRegion (coll_tl G)) (image : CarrierImage (coll_tl G) (coll_target G) U V).
  Local Notation input := (Build_Equiv@{Set Set} _ _ (collage_target15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V) (collage_target_equiv15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X solid U V)).
  Local Notation old_output := (Build_Equiv@{Set Set} _ _ (SourceComparison15.shadow_lift15@{Set Set Set Set Set Set} G X U V) (SourceComparison15.shadow_lift_equiv15@{Set Set Set Set Set Set} G X ident inside U V image)).
  Local Notation new_output := (Build_Equiv@{Set Set} _ _ (SourceTrial.shadow_lift15@{Set Set Set Set Set Set} G X U V) (SourceTrial.shadow_lift_equiv15@{Set Set Set Set Set Set} G X ident inside U V image)).
  Definition compact_value_on_original_carriers : collage0@{Set Set Set Set Set Set Set Set Set Set Set} G X U V -> cochain15@{Set Set Set Set Set} (coll_pr G) (coll_le G) (coll_weak G) (coll_rank G) U X :=
    new_output^-1 o ProjectedOnOriginal.collage_shadow15 G X U V o input^-1.

  Definition new_source_forward_agrees : (new_output : _ -> _) = (old_output : _ -> _) := idpath.
  Definition new_source_equivalence_agrees : new_output = old_output := path_equiv new_source_forward_agrees.
  Definition compact_value_agrees :
    compact_value_on_original_carriers = collage_value15 G X ident inside solid U V image.
  Proof.
    refine (ap (fun e : _ <~> _ => e^-1 o ProjectedOnOriginal.collage_shadow15 G X U V o input^-1)
              new_source_equivalence_agrees @ _).
    exact (ap (fun f => old_output^-1 o f o input^-1) (original_projection_agreement G X U V)).
  Defined.
End Value.
