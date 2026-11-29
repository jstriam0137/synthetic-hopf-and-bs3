(** Transport each matching edge along the restriction and constant calculations.
    The source coordinate is repeated over the contractible target inclusions. *)
From SyntheticHopf Require Import Carriers.Collage15 Cochains.SourceComparison12 Cochains.SourceOrigin12
  Carriers.OctonionCarrierCore Carriers.CarrierRestrictionData2
  Cochains.SourceExtension Cochains.SourceLayer Cochains.GradedSections Cochains.RegionCovers.
From HoTT Require Import Basics Types.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Lift13.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation pr := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation box := (coll_target G).
  Local Notation below := (proper_region pr).
  Local Notation face u := (include_faces pr le w u).

  Local Definition layer13 := source_layer G X 12%nat
    (fun U => cochain12 pr le w rk U X) (shadow12 G X)
    (fun U W j => @res12 C pr le w rk U W j X) (@shadow_res12 C D G X)
    (fun U => @const12 C pr le w rk U X) (shadow_const12 G X)
    (shadow_lift12 G X) (fun U V p u a s => idpath)
    (shadow_lift_constant12 G X).

  Definition shadow_lift13 U V (s : cochain13 pr le w rk U X) : shadow13 G X U V :=
    map_extension (layer13 U V) s.

  Context `{Funext} (ident : forall p, le p p)
    (inside : forall q p, pr q p -> region_inclusion (box q) (box p)).
  Definition shadow_lift_equiv13 U V (image : CarrierImage (coll_tl G) box U V)
    : IsEquiv (shadow_lift13 U V) :=
    isequiv_map_extension (layer13 U V) (shadow_lift_equiv12 G X ident inside U V image)
      (fun p => shadow_lift_equiv12 G X ident inside (below p) (box p)
        (inside_image pr (coll_tl G) box inside p))
      (fun p u => contr_inhabited_hprop _ (image p (u p (ident p)))).

  Definition shadow_lift_constant13 U V x :
    shadow_lift13 U V (const13 pr le w rk U x) = shadow_const13 G X U V x.
  Proof.
    pose (A := shadow12 G X U V).
    pose (origin := shadow_const12 G X U V x).
    pose (decode := fun z : {t : A & t = origin} =>
      ((z.1; fun p h u a => @exist X (fun y => shadow_res12 G X (face u) a z.1 = shadow_const12 G X (below p) (box p) y)
        x (ap (@shadow_res12 C D G X (below p) U (box p) V (face u) a) z.2)) : shadow13 G X U V)).
    exact (ap decode (based_contraction origin (_;shadow_lift_constant12 G X U V x))).
  Defined.
End Lift13.

Section Lift14.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation pr := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation box := (coll_target G).
  Local Notation below := (proper_region pr).
  Local Notation face u := (include_faces pr le w u).

  Local Definition layer14 := source_layer G X 13%nat
    (fun U => cochain13 pr le w rk U X) (shadow13 G X)
    (fun U W j => @res13 C pr le w rk U W j X) (@shadow_res13 C D G X)
    (fun U => @const13 C pr le w rk U X) (shadow_const13 G X)
    (shadow_lift13 G X) (fun U V p u a s => idpath)
    (shadow_lift_constant13 G X).

  Definition shadow_lift14 U V (s : cochain14 pr le w rk U X) : shadow14 G X U V :=
    map_extension (layer14 U V) s.

  Context `{Funext} (ident : forall p, le p p)
    (inside : forall q p, pr q p -> region_inclusion (box q) (box p)).
  Definition shadow_lift_equiv14 U V (image : CarrierImage (coll_tl G) box U V)
    : IsEquiv (shadow_lift14 U V) :=
    isequiv_map_extension (layer14 U V) (shadow_lift_equiv13 G X ident inside U V image)
      (fun p => shadow_lift_equiv13 G X ident inside (below p) (box p)
        (inside_image pr (coll_tl G) box inside p))
      (fun p u => contr_inhabited_hprop _ (image p (u p (ident p)))).

  Definition shadow_lift_constant14 U V x :
    shadow_lift14 U V (const14 pr le w rk U x) = shadow_const14 G X U V x.
  Proof.
    pose (A := shadow13 G X U V).
    pose (origin := shadow_const13 G X U V x).
    pose (decode := fun z : {t : A & t = origin} =>
      ((z.1; fun p h u a => @exist X (fun y => shadow_res13 G X (face u) a z.1 = shadow_const13 G X (below p) (box p) y)
        x (ap (@shadow_res13 C D G X (below p) U (box p) V (face u) a) z.2)) : shadow14 G X U V)).
    exact (ap decode (based_contraction origin (_;shadow_lift_constant13 G X U V x))).
  Defined.
End Lift14.
