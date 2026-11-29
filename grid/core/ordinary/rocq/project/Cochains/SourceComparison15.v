From SyntheticHopf Require Export Cochains.SourceComparison8 Cochains.SourceComparison12 Cochains.SourceComparison14.
(** Transport each matching edge along the restriction and constant calculations.
    The source coordinate is repeated over the contractible target inclusions. *)
From SyntheticHopf Require Import Carriers.Collage15 Cochains.SourceComparison12 Cochains.SourceOrigin12
  Carriers.OctonionCarrierCore Carriers.CarrierRestrictionData2
  Cochains.SourceExtension Cochains.SourceLayer Cochains.GradedSections Cochains.RegionCovers.
From HoTT Require Import Basics Types.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Lift15.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation pr := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation box := (coll_target G).
  Local Notation below := (proper_region pr).
  Local Notation face u := (include_faces pr le w u).

  Local Definition layer15 := source_layer G X 14%nat
    (fun U => cochain14 pr le w rk U X) (shadow14 G X)
    (fun U W j => @res14 C pr le w rk U W j X) (@shadow_res14 C D G X)
    (fun U => @const14 C pr le w rk U X) (shadow_const14 G X)
    (shadow_lift14 G X) (fun U V p u a s => idpath)
    (shadow_lift_constant14 G X).

  Definition shadow_lift15 U V (s : cochain15 pr le w rk U X) : shadow15 G X U V :=
    map_extension (layer15 U V) s.

  Context `{Funext} (ident : forall p, le p p)
    (inside : forall q p, pr q p -> region_inclusion (box q) (box p)).
  Definition shadow_lift_equiv15 U V (image : CarrierImage (coll_tl G) box U V)
    : IsEquiv (shadow_lift15 U V) :=
    isequiv_map_extension (layer15 U V) (shadow_lift_equiv14 G X ident inside U V image)
      (fun p => shadow_lift_equiv14 G X ident inside (below p) (box p)
        (inside_image pr (coll_tl G) box inside p))
      (fun p u => contr_inhabited_hprop _ (image p (u p (ident p)))).
End Lift15.
