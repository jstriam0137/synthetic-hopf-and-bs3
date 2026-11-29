(** Transport each matching edge along the restriction and constant calculations.
    The source coordinate is repeated over the contractible target inclusions. *)
From SyntheticHopf Require Import Carriers.Collage15 Cochains.SourceComparison7 Cochains.SourceComparison8 Cochains.SourceComparison12
  Carriers.OctonionCarrierCore Carriers.CarrierRestrictionData2
  Cochains.SourceExtension Cochains.SourceLayer Cochains.GradedSections Cochains.RegionCovers.
From HoTT Require Import Basics Types.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Origin8.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation pr := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation box := (coll_target G).
  Local Notation below := (proper_region pr).
  Local Notation face u := (include_faces pr le w u).

  Context (U : C -> Type0) (V : DecidableRegion (coll_tl G)) (x : X).
  Local Notation origin := (shadow_const7 G X U V x).
  Local Definition decode8 (z : {t : shadow7 G X U V & t = origin}) : shadow8 G X U V :=
    (z.1; fun p h u a => (x; ap (@shadow_res7 C D G X (below p) U (box p) V (face u) a) z.2)).
  Definition shadow_lift_constant8 :
    shadow_lift8 G X U V (const8 pr le w rk U x) = shadow_const8 G X U V x :=
    ap decode8 (based_contraction origin
      ((shadow_lift7 G X U V (const7 pr le w rk U x));1)).
End Origin8.

Section Origin9.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation pr := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation box := (coll_target G).
  Local Notation below := (proper_region pr).
  Local Notation face u := (include_faces pr le w u).

  Context (U : C -> Type0) (V : DecidableRegion (coll_tl G)) (x : X).
  Local Notation origin := (shadow_const8 G X U V x).
  Local Definition decode9 (z : {t : shadow8 G X U V & t = origin}) : shadow9 G X U V :=
    (z.1; fun p h u a => (x; ap (@shadow_res8 C D G X (below p) U (box p) V (face u) a) z.2)).
  Definition shadow_lift_constant9 :
    shadow_lift9 G X U V (const9 pr le w rk U x) = shadow_const9 G X U V x :=
    ap decode9 (based_contraction origin
      ((shadow_lift8 G X U V (const8 pr le w rk U x));shadow_lift_constant8 G X U V x)).
End Origin9.

Section Origin10.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation pr := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation box := (coll_target G).
  Local Notation below := (proper_region pr).
  Local Notation face u := (include_faces pr le w u).

  Context (U : C -> Type0) (V : DecidableRegion (coll_tl G)) (x : X).
  Local Notation origin := (shadow_const9 G X U V x).
  Local Definition decode10 (z : {t : shadow9 G X U V & t = origin}) : shadow10 G X U V :=
    (z.1; fun p h u a => (x; ap (@shadow_res9 C D G X (below p) U (box p) V (face u) a) z.2)).
  Definition shadow_lift_constant10 :
    shadow_lift10 G X U V (const10 pr le w rk U x) = shadow_const10 G X U V x :=
    ap decode10 (based_contraction origin
      ((shadow_lift9 G X U V (const9 pr le w rk U x));shadow_lift_constant9 G X U V x)).
End Origin10.

Section Origin11.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation pr := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation box := (coll_target G).
  Local Notation below := (proper_region pr).
  Local Notation face u := (include_faces pr le w u).

  Context (U : C -> Type0) (V : DecidableRegion (coll_tl G)) (x : X).
  Local Notation origin := (shadow_const10 G X U V x).
  Local Definition decode11 (z : {t : shadow10 G X U V & t = origin}) : shadow11 G X U V :=
    (z.1; fun p h u a => (x; ap (@shadow_res10 C D G X (below p) U (box p) V (face u) a) z.2)).
  Definition shadow_lift_constant11 :
    shadow_lift11 G X U V (const11 pr le w rk U x) = shadow_const11 G X U V x :=
    ap decode11 (based_contraction origin
      ((shadow_lift10 G X U V (const10 pr le w rk U x));shadow_lift_constant10 G X U V x)).
End Origin11.

Section Origin12.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation pr := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation box := (coll_target G).
  Local Notation below := (proper_region pr).
  Local Notation face u := (include_faces pr le w u).

  Context (U : C -> Type0) (V : DecidableRegion (coll_tl G)) (x : X).
  Local Notation origin := (shadow_const11 G X U V x).
  Local Definition decode12 (z : {t : shadow11 G X U V & t = origin}) : shadow12 G X U V :=
    (z.1; fun p h u a => (x; ap (@shadow_res11 C D G X (below p) U (box p) V (face u) a) z.2)).
  Definition shadow_lift_constant12 :
    shadow_lift12 G X U V (const12 pr le w rk U x) = shadow_const12 G X U V x :=
    ap decode12 (based_contraction origin
      ((shadow_lift11 G X U V (const11 pr le w rk U x));shadow_lift_constant11 G X U V x)).
End Origin12.
