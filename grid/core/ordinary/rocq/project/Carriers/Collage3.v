(** Native two-zone cell extensions, source shadow and both projections. *)
From SyntheticHopf Require Export Carriers.CollageBase.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Rank1.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage1 (U : Reg) (V : Target) : Type0 :=
    {s : collage0 G X U V & forall p, coll_rank G p = 0%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res0 G X (face u) a s = collage_const0 G X (below p) (box p) x}}.
  Definition collage_res1 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage1 W B) : collage1 U A :=
    (collage_res0 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const1 U V (x : X) : collage1 U V :=
    (collage_const0 G X U V x;fun p h u a => (x;idpath)).
  Definition shadow1 (U : Reg) (V : Target) : Type0 :=
    {s : shadow0 G X U V & forall p, coll_rank G p = 0%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res0 G X (face u) a s = shadow_const0 G X (below p) (box p) x}}.
  Definition shadow_res1 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow1 W B) : shadow1 U A :=
    (shadow_res0 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const1 U V (x : X) : shadow1 U V :=
    (shadow_const0 G X U V x;fun p h u a => (x;idpath)).
  Definition collage_shadow1 U V (s : collage1 U V) : shadow1 U V :=
    (collage_shadow0 G X U V s.1;fun p h u a =>
      ((s.2 p h u a).1;ap (collage_shadow0 G X (below p) (box p)) (s.2 p h u a).2)).
  Definition collage_target1 U V (s : collage1 U V) : collage0 G X U V :=
    collage_target0 G X U V s.1.
End Rank1.

Section Rank2.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage2 (U : Reg) (V : Target) : Type0 :=
    {s : collage1 G X U V & forall p, coll_rank G p = 1%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res1 G X (face u) a s = collage_const1 G X (below p) (box p) x}}.
  Definition collage_res2 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage2 W B) : collage2 U A :=
    (collage_res1 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const2 U V (x : X) : collage2 U V :=
    (collage_const1 G X U V x;fun p h u a => (x;idpath)).
  Definition shadow2 (U : Reg) (V : Target) : Type0 :=
    {s : shadow1 G X U V & forall p, coll_rank G p = 1%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res1 G X (face u) a s = shadow_const1 G X (below p) (box p) x}}.
  Definition shadow_res2 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow2 W B) : shadow2 U A :=
    (shadow_res1 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const2 U V (x : X) : shadow2 U V :=
    (shadow_const1 G X U V x;fun p h u a => (x;idpath)).
  Definition collage_shadow2 U V (s : collage2 U V) : shadow2 U V :=
    (collage_shadow1 G X U V s.1;fun p h u a =>
      ((s.2 p h u a).1;ap (collage_shadow1 G X (below p) (box p)) (s.2 p h u a).2)).
  Definition collage_target2 U V (s : collage2 U V) : collage0 G X U V :=
    collage_target1 G X U V s.1.
End Rank2.

Section Rank3.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage3 (U : Reg) (V : Target) : Type0 :=
    {s : collage2 G X U V & forall p, coll_rank G p = 2%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res2 G X (face u) a s = collage_const2 G X (below p) (box p) x}}.
  Definition collage_res3 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage3 W B) : collage3 U A :=
    (collage_res2 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const3 U V (x : X) : collage3 U V :=
    (collage_const2 G X U V x;fun p h u a => (x;idpath)).
  Definition shadow3 (U : Reg) (V : Target) : Type0 :=
    {s : shadow2 G X U V & forall p, coll_rank G p = 2%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res2 G X (face u) a s = shadow_const2 G X (below p) (box p) x}}.
  Definition shadow_res3 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow3 W B) : shadow3 U A :=
    (shadow_res2 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const3 U V (x : X) : shadow3 U V :=
    (shadow_const2 G X U V x;fun p h u a => (x;idpath)).
  Definition collage_shadow3 U V (s : collage3 U V) : shadow3 U V :=
    (collage_shadow2 G X U V s.1;fun p h u a =>
      ((s.2 p h u a).1;ap (collage_shadow2 G X (below p) (box p)) (s.2 p h u a).2)).
  Definition collage_target3 U V (s : collage3 U V) : collage0 G X U V :=
    collage_target2 G X U V s.1.
End Rank3.
