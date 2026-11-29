(** Native two-zone cell extensions, source shadow and both projections. *)
From SyntheticHopf Require Export Carriers.Collage3.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Rank4.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage4 (U : Reg) (V : Target) : Type0 :=
    {s : collage3 G X U V & forall p, coll_rank G p = 3%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res3 G X (face u) a s = collage_const3 G X (below p) (box p) x}}.
  Definition collage_res4 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage4 W B) : collage4 U A :=
    (collage_res3 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const4 U V (x : X) : collage4 U V :=
    (collage_const3 G X U V x;fun p h u a => (x;idpath)).
  Definition shadow4 (U : Reg) (V : Target) : Type0 :=
    {s : shadow3 G X U V & forall p, coll_rank G p = 3%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res3 G X (face u) a s = shadow_const3 G X (below p) (box p) x}}.
  Definition shadow_res4 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow4 W B) : shadow4 U A :=
    (shadow_res3 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const4 U V (x : X) : shadow4 U V :=
    (shadow_const3 G X U V x;fun p h u a => (x;idpath)).
  Definition collage_shadow4 U V (s : collage4 U V) : shadow4 U V :=
    (collage_shadow3 G X U V s.1;fun p h u a =>
      ((s.2 p h u a).1;ap (collage_shadow3 G X (below p) (box p)) (s.2 p h u a).2)).
  Definition collage_target4 U V (s : collage4 U V) : collage0 G X U V :=
    collage_target3 G X U V s.1.
End Rank4.

Section Rank5.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage5 (U : Reg) (V : Target) : Type0 :=
    {s : collage4 G X U V & forall p, coll_rank G p = 4%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res4 G X (face u) a s = collage_const4 G X (below p) (box p) x}}.
  Definition collage_res5 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage5 W B) : collage5 U A :=
    (collage_res4 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const5 U V (x : X) : collage5 U V :=
    (collage_const4 G X U V x;fun p h u a => (x;idpath)).
  Definition shadow5 (U : Reg) (V : Target) : Type0 :=
    {s : shadow4 G X U V & forall p, coll_rank G p = 4%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res4 G X (face u) a s = shadow_const4 G X (below p) (box p) x}}.
  Definition shadow_res5 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow5 W B) : shadow5 U A :=
    (shadow_res4 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const5 U V (x : X) : shadow5 U V :=
    (shadow_const4 G X U V x;fun p h u a => (x;idpath)).
  Definition collage_shadow5 U V (s : collage5 U V) : shadow5 U V :=
    (collage_shadow4 G X U V s.1;fun p h u a =>
      ((s.2 p h u a).1;ap (collage_shadow4 G X (below p) (box p)) (s.2 p h u a).2)).
  Definition collage_target5 U V (s : collage5 U V) : collage0 G X U V :=
    collage_target4 G X U V s.1.
End Rank5.

Section Rank6.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage6 (U : Reg) (V : Target) : Type0 :=
    {s : collage5 G X U V & forall p, coll_rank G p = 5%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res5 G X (face u) a s = collage_const5 G X (below p) (box p) x}}.
  Definition collage_res6 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage6 W B) : collage6 U A :=
    (collage_res5 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const6 U V (x : X) : collage6 U V :=
    (collage_const5 G X U V x;fun p h u a => (x;idpath)).
  Definition shadow6 (U : Reg) (V : Target) : Type0 :=
    {s : shadow5 G X U V & forall p, coll_rank G p = 5%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res5 G X (face u) a s = shadow_const5 G X (below p) (box p) x}}.
  Definition shadow_res6 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow6 W B) : shadow6 U A :=
    (shadow_res5 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const6 U V (x : X) : shadow6 U V :=
    (shadow_const5 G X U V x;fun p h u a => (x;idpath)).
  Definition collage_shadow6 U V (s : collage6 U V) : shadow6 U V :=
    (collage_shadow5 G X U V s.1;fun p h u a =>
      ((s.2 p h u a).1;ap (collage_shadow5 G X (below p) (box p)) (s.2 p h u a).2)).
  Definition collage_target6 U V (s : collage6 U V) : collage0 G X U V :=
    collage_target5 G X U V s.1.
End Rank6.

Section Rank7.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage7 (U : Reg) (V : Target) : Type0 :=
    {s : collage6 G X U V & forall p, coll_rank G p = 6%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res6 G X (face u) a s = collage_const6 G X (below p) (box p) x}}.
  Definition collage_res7 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage7 W B) : collage7 U A :=
    (collage_res6 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const7 U V (x : X) : collage7 U V :=
    (collage_const6 G X U V x;fun p h u a => (x;idpath)).
  Definition shadow7 (U : Reg) (V : Target) : Type0 :=
    {s : shadow6 G X U V & forall p, coll_rank G p = 6%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res6 G X (face u) a s = shadow_const6 G X (below p) (box p) x}}.
  Definition shadow_res7 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow7 W B) : shadow7 U A :=
    (shadow_res6 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const7 U V (x : X) : shadow7 U V :=
    (shadow_const6 G X U V x;fun p h u a => (x;idpath)).
  Definition collage_shadow7 U V (s : collage7 U V) : shadow7 U V :=
    (collage_shadow6 G X U V s.1;fun p h u a =>
      ((s.2 p h u a).1;ap (collage_shadow6 G X (below p) (box p)) (s.2 p h u a).2)).
  Definition collage_target7 U V (s : collage7 U V) : collage0 G X U V :=
    collage_target6 G X U V s.1.
End Rank7.
