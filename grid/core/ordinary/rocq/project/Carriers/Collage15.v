(** Native two-zone cell extensions, source shadow and both projections. *)
From SyntheticHopf Require Export Carriers.Collage7.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
From SyntheticHopf Require Import Cochains.CochainMatching.

Local Definition match_image {X A B : Type0} (f : A -> B) (a : A) (c : X -> A)
  (b : B) (d : X -> B) (r : f a = b) (u : forall x, f (c x) = d x)
  (s : {x : X & a = c x}) : {x : X & b = d x} :=
  (s.1; transport_two (@paths B) r (u s.1) (ap f s.2)).

Local Definition based_contraction {A : Type0} (a : A) (s : {z : A & z = a})
  : s = (a;idpath).
Proof. destruct s as [z p]. destruct p. reflexivity. Defined.

Local Definition project_origin7 {C D : Type0} (G : CollageGeometry C D) (X : Type0) U V x :
  collage_shadow7 G X U V (collage_const7 G X U V x) = shadow_const7 G X U V x := idpath.

Section Rank8.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage8 (U : Reg) (V : Target) : Type0 :=
    {s : collage7 G X U V & forall p, coll_rank G p = 7%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res7 G X (face u) a s = collage_const7 G X (below p) (box p) x}}.
  Definition collage_res8 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage8 W B) : collage8 U A :=
    (collage_res7 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const8 U V (x : X) : collage8 U V :=
    (collage_const7 G X U V x;fun p h u a => @exist X
      (fun y => collage_const7 G X (below p) (box p) x = collage_const7 G X (below p) (box p) y)
      x idpath).
  Definition shadow8 (U : Reg) (V : Target) : Type0 :=
    {s : shadow7 G X U V & forall p, coll_rank G p = 7%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res7 G X (face u) a s = shadow_const7 G X (below p) (box p) x}}.
  Definition shadow_res8 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow8 W B) : shadow8 U A :=
    (shadow_res7 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const8 U V (x : X) : shadow8 U V :=
    (shadow_const7 G X U V x;fun p h u a => @exist X
      (fun y => shadow_const7 G X (below p) (box p) x = shadow_const7 G X (below p) (box p) y)
      x idpath).
  Local Definition project_restriction7 U V p (u : cert U p) (a : region_inclusion (box p) V)
    (s : collage7 G X U V) :
    collage_shadow7 G X (below p) (box p) (collage_res7 G X (face u) a s)
    = shadow_res7 G X (face u) a (collage_shadow7 G X U V s) := idpath.
  Definition collage_shadow8 U V (s : collage8 U V) : shadow8 U V :=
    (collage_shadow7 G X U V s.1;fun p h u a =>
      match_image (collage_shadow7 G X (below p) (box p)) (collage_res7 G X (face u) a s.1)
        (collage_const7 G X (below p) (box p)) (shadow_res7 G X (face u) a (collage_shadow7 G X U V s.1))
        (shadow_const7 G X (below p) (box p)) (project_restriction7 U V p u a s.1)
        (project_origin7 G X (below p) (box p)) (s.2 p h u a)).
  Local Definition project_origin8 U V x :
    collage_shadow8 U V (collage_const8 U V x) = shadow_const8 U V x.
  Proof.
    pose (A := shadow7 G X U V).
    pose (origin := shadow_const7 G X U V x).
    pose (decode := fun z : {t : A & t = origin} =>
      ((z.1; fun p h u a => @exist X (fun y => shadow_res7 G X (face u) a z.1 = shadow_const7 G X (below p) (box p) y)
          x (ap (@shadow_res7 C D G X (below p) U (box p) V (face u) a) z.2)) : shadow8 U V)).
    exact (ap decode (based_contraction origin (_;project_origin7 G X U V x))).
  Defined.
  Definition collage_target8 U V (s : collage8 U V) : collage0 G X U V :=
    collage_target7 G X U V s.1.
End Rank8.

Section Rank9.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage9 (U : Reg) (V : Target) : Type0 :=
    {s : collage8 G X U V & forall p, coll_rank G p = 8%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res8 G X (face u) a s = collage_const8 G X (below p) (box p) x}}.
  Definition collage_res9 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage9 W B) : collage9 U A :=
    (collage_res8 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const9 U V (x : X) : collage9 U V :=
    (collage_const8 G X U V x;fun p h u a => @exist X
      (fun y => collage_const8 G X (below p) (box p) x = collage_const8 G X (below p) (box p) y)
      x idpath).
  Definition shadow9 (U : Reg) (V : Target) : Type0 :=
    {s : shadow8 G X U V & forall p, coll_rank G p = 8%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res8 G X (face u) a s = shadow_const8 G X (below p) (box p) x}}.
  Definition shadow_res9 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow9 W B) : shadow9 U A :=
    (shadow_res8 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const9 U V (x : X) : shadow9 U V :=
    (shadow_const8 G X U V x;fun p h u a => @exist X
      (fun y => shadow_const8 G X (below p) (box p) x = shadow_const8 G X (below p) (box p) y)
      x idpath).
  Local Definition project_restriction8 U V p (u : cert U p) (a : region_inclusion (box p) V)
    (s : collage8 G X U V) :
    collage_shadow8 G X (below p) (box p) (collage_res8 G X (face u) a s)
    = shadow_res8 G X (face u) a (collage_shadow8 G X U V s) := idpath.
  Definition collage_shadow9 U V (s : collage9 U V) : shadow9 U V :=
    (collage_shadow8 G X U V s.1;fun p h u a =>
      match_image (collage_shadow8 G X (below p) (box p)) (collage_res8 G X (face u) a s.1)
        (collage_const8 G X (below p) (box p)) (shadow_res8 G X (face u) a (collage_shadow8 G X U V s.1))
        (shadow_const8 G X (below p) (box p)) (project_restriction8 U V p u a s.1)
        (project_origin8 G X (below p) (box p)) (s.2 p h u a)).
  Local Definition project_origin9 U V x :
    collage_shadow9 U V (collage_const9 U V x) = shadow_const9 U V x.
  Proof.
    pose (A := shadow8 G X U V).
    pose (origin := shadow_const8 G X U V x).
    pose (decode := fun z : {t : A & t = origin} =>
      ((z.1; fun p h u a => @exist X (fun y => shadow_res8 G X (face u) a z.1 = shadow_const8 G X (below p) (box p) y)
          x (ap (@shadow_res8 C D G X (below p) U (box p) V (face u) a) z.2)) : shadow9 U V)).
    exact (ap decode (based_contraction origin (_;project_origin8 G X U V x))).
  Defined.
  Definition collage_target9 U V (s : collage9 U V) : collage0 G X U V :=
    collage_target8 G X U V s.1.
End Rank9.

Section Rank10.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage10 (U : Reg) (V : Target) : Type0 :=
    {s : collage9 G X U V & forall p, coll_rank G p = 9%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res9 G X (face u) a s = collage_const9 G X (below p) (box p) x}}.
  Definition collage_res10 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage10 W B) : collage10 U A :=
    (collage_res9 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const10 U V (x : X) : collage10 U V :=
    (collage_const9 G X U V x;fun p h u a => @exist X
      (fun y => collage_const9 G X (below p) (box p) x = collage_const9 G X (below p) (box p) y)
      x idpath).
  Definition shadow10 (U : Reg) (V : Target) : Type0 :=
    {s : shadow9 G X U V & forall p, coll_rank G p = 9%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res9 G X (face u) a s = shadow_const9 G X (below p) (box p) x}}.
  Definition shadow_res10 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow10 W B) : shadow10 U A :=
    (shadow_res9 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const10 U V (x : X) : shadow10 U V :=
    (shadow_const9 G X U V x;fun p h u a => @exist X
      (fun y => shadow_const9 G X (below p) (box p) x = shadow_const9 G X (below p) (box p) y)
      x idpath).
  Local Definition project_restriction9 U V p (u : cert U p) (a : region_inclusion (box p) V)
    (s : collage9 G X U V) :
    collage_shadow9 G X (below p) (box p) (collage_res9 G X (face u) a s)
    = shadow_res9 G X (face u) a (collage_shadow9 G X U V s) := idpath.
  Definition collage_shadow10 U V (s : collage10 U V) : shadow10 U V :=
    (collage_shadow9 G X U V s.1;fun p h u a =>
      match_image (collage_shadow9 G X (below p) (box p)) (collage_res9 G X (face u) a s.1)
        (collage_const9 G X (below p) (box p)) (shadow_res9 G X (face u) a (collage_shadow9 G X U V s.1))
        (shadow_const9 G X (below p) (box p)) (project_restriction9 U V p u a s.1)
        (project_origin9 G X (below p) (box p)) (s.2 p h u a)).
  Local Definition project_origin10 U V x :
    collage_shadow10 U V (collage_const10 U V x) = shadow_const10 U V x.
  Proof.
    pose (A := shadow9 G X U V).
    pose (origin := shadow_const9 G X U V x).
    pose (decode := fun z : {t : A & t = origin} =>
      ((z.1; fun p h u a => @exist X (fun y => shadow_res9 G X (face u) a z.1 = shadow_const9 G X (below p) (box p) y)
          x (ap (@shadow_res9 C D G X (below p) U (box p) V (face u) a) z.2)) : shadow10 U V)).
    exact (ap decode (based_contraction origin (_;project_origin9 G X U V x))).
  Defined.
  Definition collage_target10 U V (s : collage10 U V) : collage0 G X U V :=
    collage_target9 G X U V s.1.
End Rank10.

Section Rank11.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage11 (U : Reg) (V : Target) : Type0 :=
    {s : collage10 G X U V & forall p, coll_rank G p = 10%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res10 G X (face u) a s = collage_const10 G X (below p) (box p) x}}.
  Definition collage_res11 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage11 W B) : collage11 U A :=
    (collage_res10 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const11 U V (x : X) : collage11 U V :=
    (collage_const10 G X U V x;fun p h u a => @exist X
      (fun y => collage_const10 G X (below p) (box p) x = collage_const10 G X (below p) (box p) y)
      x idpath).
  Definition shadow11 (U : Reg) (V : Target) : Type0 :=
    {s : shadow10 G X U V & forall p, coll_rank G p = 10%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res10 G X (face u) a s = shadow_const10 G X (below p) (box p) x}}.
  Definition shadow_res11 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow11 W B) : shadow11 U A :=
    (shadow_res10 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const11 U V (x : X) : shadow11 U V :=
    (shadow_const10 G X U V x;fun p h u a => @exist X
      (fun y => shadow_const10 G X (below p) (box p) x = shadow_const10 G X (below p) (box p) y)
      x idpath).
  Local Definition project_restriction10 U V p (u : cert U p) (a : region_inclusion (box p) V)
    (s : collage10 G X U V) :
    collage_shadow10 G X (below p) (box p) (collage_res10 G X (face u) a s)
    = shadow_res10 G X (face u) a (collage_shadow10 G X U V s) := idpath.
  Definition collage_shadow11 U V (s : collage11 U V) : shadow11 U V :=
    (collage_shadow10 G X U V s.1;fun p h u a =>
      match_image (collage_shadow10 G X (below p) (box p)) (collage_res10 G X (face u) a s.1)
        (collage_const10 G X (below p) (box p)) (shadow_res10 G X (face u) a (collage_shadow10 G X U V s.1))
        (shadow_const10 G X (below p) (box p)) (project_restriction10 U V p u a s.1)
        (project_origin10 G X (below p) (box p)) (s.2 p h u a)).
  Local Definition project_origin11 U V x :
    collage_shadow11 U V (collage_const11 U V x) = shadow_const11 U V x.
  Proof.
    pose (A := shadow10 G X U V).
    pose (origin := shadow_const10 G X U V x).
    pose (decode := fun z : {t : A & t = origin} =>
      ((z.1; fun p h u a => @exist X (fun y => shadow_res10 G X (face u) a z.1 = shadow_const10 G X (below p) (box p) y)
          x (ap (@shadow_res10 C D G X (below p) U (box p) V (face u) a) z.2)) : shadow11 U V)).
    exact (ap decode (based_contraction origin (_;project_origin10 G X U V x))).
  Defined.
  Definition collage_target11 U V (s : collage11 U V) : collage0 G X U V :=
    collage_target10 G X U V s.1.
End Rank11.

Section Rank12.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage12 (U : Reg) (V : Target) : Type0 :=
    {s : collage11 G X U V & forall p, coll_rank G p = 11%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res11 G X (face u) a s = collage_const11 G X (below p) (box p) x}}.
  Definition collage_res12 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage12 W B) : collage12 U A :=
    (collage_res11 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const12 U V (x : X) : collage12 U V :=
    (collage_const11 G X U V x;fun p h u a => @exist X
      (fun y => collage_const11 G X (below p) (box p) x = collage_const11 G X (below p) (box p) y)
      x idpath).
  Definition shadow12 (U : Reg) (V : Target) : Type0 :=
    {s : shadow11 G X U V & forall p, coll_rank G p = 11%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res11 G X (face u) a s = shadow_const11 G X (below p) (box p) x}}.
  Definition shadow_res12 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow12 W B) : shadow12 U A :=
    (shadow_res11 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const12 U V (x : X) : shadow12 U V :=
    (shadow_const11 G X U V x;fun p h u a => @exist X
      (fun y => shadow_const11 G X (below p) (box p) x = shadow_const11 G X (below p) (box p) y)
      x idpath).
  Local Definition project_restriction11 U V p (u : cert U p) (a : region_inclusion (box p) V)
    (s : collage11 G X U V) :
    collage_shadow11 G X (below p) (box p) (collage_res11 G X (face u) a s)
    = shadow_res11 G X (face u) a (collage_shadow11 G X U V s) := idpath.
  Definition collage_shadow12 U V (s : collage12 U V) : shadow12 U V :=
    (collage_shadow11 G X U V s.1;fun p h u a =>
      match_image (collage_shadow11 G X (below p) (box p)) (collage_res11 G X (face u) a s.1)
        (collage_const11 G X (below p) (box p)) (shadow_res11 G X (face u) a (collage_shadow11 G X U V s.1))
        (shadow_const11 G X (below p) (box p)) (project_restriction11 U V p u a s.1)
        (project_origin11 G X (below p) (box p)) (s.2 p h u a)).
  Local Definition project_origin12 U V x :
    collage_shadow12 U V (collage_const12 U V x) = shadow_const12 U V x.
  Proof.
    pose (A := shadow11 G X U V).
    pose (origin := shadow_const11 G X U V x).
    pose (decode := fun z : {t : A & t = origin} =>
      ((z.1; fun p h u a => @exist X (fun y => shadow_res11 G X (face u) a z.1 = shadow_const11 G X (below p) (box p) y)
          x (ap (@shadow_res11 C D G X (below p) U (box p) V (face u) a) z.2)) : shadow12 U V)).
    exact (ap decode (based_contraction origin (_;project_origin11 G X U V x))).
  Defined.
  Definition collage_target12 U V (s : collage12 U V) : collage0 G X U V :=
    collage_target11 G X U V s.1.
End Rank12.

Section Rank13.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage13 (U : Reg) (V : Target) : Type0 :=
    {s : collage12 G X U V & forall p, coll_rank G p = 12%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res12 G X (face u) a s = collage_const12 G X (below p) (box p) x}}.
  Definition collage_res13 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage13 W B) : collage13 U A :=
    (collage_res12 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const13 U V (x : X) : collage13 U V :=
    (collage_const12 G X U V x;fun p h u a => @exist X
      (fun y => collage_const12 G X (below p) (box p) x = collage_const12 G X (below p) (box p) y)
      x idpath).
  Definition shadow13 (U : Reg) (V : Target) : Type0 :=
    {s : shadow12 G X U V & forall p, coll_rank G p = 12%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res12 G X (face u) a s = shadow_const12 G X (below p) (box p) x}}.
  Definition shadow_res13 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow13 W B) : shadow13 U A :=
    (shadow_res12 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const13 U V (x : X) : shadow13 U V :=
    (shadow_const12 G X U V x;fun p h u a => @exist X
      (fun y => shadow_const12 G X (below p) (box p) x = shadow_const12 G X (below p) (box p) y)
      x idpath).
  Local Definition project_restriction12 U V p (u : cert U p) (a : region_inclusion (box p) V)
    (s : collage12 G X U V) :
    collage_shadow12 G X (below p) (box p) (collage_res12 G X (face u) a s)
    = shadow_res12 G X (face u) a (collage_shadow12 G X U V s) := idpath.
  Definition collage_shadow13 U V (s : collage13 U V) : shadow13 U V :=
    (collage_shadow12 G X U V s.1;fun p h u a =>
      match_image (collage_shadow12 G X (below p) (box p)) (collage_res12 G X (face u) a s.1)
        (collage_const12 G X (below p) (box p)) (shadow_res12 G X (face u) a (collage_shadow12 G X U V s.1))
        (shadow_const12 G X (below p) (box p)) (project_restriction12 U V p u a s.1)
        (project_origin12 G X (below p) (box p)) (s.2 p h u a)).
  Local Definition project_origin13 U V x :
    collage_shadow13 U V (collage_const13 U V x) = shadow_const13 U V x.
  Proof.
    pose (A := shadow12 G X U V).
    pose (origin := shadow_const12 G X U V x).
    pose (decode := fun z : {t : A & t = origin} =>
      ((z.1; fun p h u a => @exist X (fun y => shadow_res12 G X (face u) a z.1 = shadow_const12 G X (below p) (box p) y)
          x (ap (@shadow_res12 C D G X (below p) U (box p) V (face u) a) z.2)) : shadow13 U V)).
    exact (ap decode (based_contraction origin (_;project_origin12 G X U V x))).
  Defined.
  Definition collage_target13 U V (s : collage13 U V) : collage0 G X U V :=
    collage_target12 G X U V s.1.
End Rank13.

Section Rank14.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage14 (U : Reg) (V : Target) : Type0 :=
    {s : collage13 G X U V & forall p, coll_rank G p = 13%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res13 G X (face u) a s = collage_const13 G X (below p) (box p) x}}.
  Definition collage_res14 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage14 W B) : collage14 U A :=
    (collage_res13 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const14 U V (x : X) : collage14 U V :=
    (collage_const13 G X U V x;fun p h u a => @exist X
      (fun y => collage_const13 G X (below p) (box p) x = collage_const13 G X (below p) (box p) y)
      x idpath).
  Definition shadow14 (U : Reg) (V : Target) : Type0 :=
    {s : shadow13 G X U V & forall p, coll_rank G p = 13%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res13 G X (face u) a s = shadow_const13 G X (below p) (box p) x}}.
  Definition shadow_res14 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow14 W B) : shadow14 U A :=
    (shadow_res13 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const14 U V (x : X) : shadow14 U V :=
    (shadow_const13 G X U V x;fun p h u a => @exist X
      (fun y => shadow_const13 G X (below p) (box p) x = shadow_const13 G X (below p) (box p) y)
      x idpath).
  Local Definition project_restriction13 U V p (u : cert U p) (a : region_inclusion (box p) V)
    (s : collage13 G X U V) :
    collage_shadow13 G X (below p) (box p) (collage_res13 G X (face u) a s)
    = shadow_res13 G X (face u) a (collage_shadow13 G X U V s) := idpath.
  Definition collage_shadow14 U V (s : collage14 U V) : shadow14 U V :=
    (collage_shadow13 G X U V s.1;fun p h u a =>
      match_image (collage_shadow13 G X (below p) (box p)) (collage_res13 G X (face u) a s.1)
        (collage_const13 G X (below p) (box p)) (shadow_res13 G X (face u) a (collage_shadow13 G X U V s.1))
        (shadow_const13 G X (below p) (box p)) (project_restriction13 U V p u a s.1)
        (project_origin13 G X (below p) (box p)) (s.2 p h u a)).
  Local Definition project_origin14 U V x :
    collage_shadow14 U V (collage_const14 U V x) = shadow_const14 U V x.
  Proof.
    pose (A := shadow13 G X U V).
    pose (origin := shadow_const13 G X U V x).
    pose (decode := fun z : {t : A & t = origin} =>
      ((z.1; fun p h u a => @exist X (fun y => shadow_res13 G X (face u) a z.1 = shadow_const13 G X (below p) (box p) y)
          x (ap (@shadow_res13 C D G X (below p) U (box p) V (face u) a) z.2)) : shadow14 U V)).
    exact (ap decode (based_contraction origin (_;project_origin13 G X U V x))).
  Defined.
  Definition collage_target14 U V (s : collage14 U V) : collage0 G X U V :=
    collage_target13 G X U V s.1.
End Rank14.

Section Rank15.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage15 (U : Reg) (V : Target) : Type0 :=
    {s : collage14 G X U V & forall p, coll_rank G p = 14%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        collage_res14 G X (face u) a s = collage_const14 G X (below p) (box p) x}}.
  Definition collage_res15 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage15 W B) : collage15 U A :=
    (collage_res14 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition collage_const15 U V (x : X) : collage15 U V :=
    (collage_const14 G X U V x;fun p h u a => @exist X
      (fun y => collage_const14 G X (below p) (box p) x = collage_const14 G X (below p) (box p) y)
      x idpath).
  Definition shadow15 (U : Reg) (V : Target) : Type0 :=
    {s : shadow14 G X U V & forall p, coll_rank G p = 14%nat -> forall (u : cert U p)
      (a : region_inclusion (box p) V), {x : X &
        shadow_res14 G X (face u) a s = shadow_const14 G X (below p) (box p) x}}.
  Definition shadow_res15 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow15 W B) : shadow15 U A :=
    (shadow_res14 G X k j s.1;fun p h u a => s.2 p h (map_certificate (coll_le G) k u)
      (fun d v => j d (a d v))).
  Definition shadow_const15 U V (x : X) : shadow15 U V :=
    (shadow_const14 G X U V x;fun p h u a => @exist X
      (fun y => shadow_const14 G X (below p) (box p) x = shadow_const14 G X (below p) (box p) y)
      x idpath).
  Local Definition project_restriction14 U V p (u : cert U p) (a : region_inclusion (box p) V)
    (s : collage14 G X U V) :
    collage_shadow14 G X (below p) (box p) (collage_res14 G X (face u) a s)
    = shadow_res14 G X (face u) a (collage_shadow14 G X U V s) := idpath.
  Definition collage_shadow15 U V (s : collage15 U V) : shadow15 U V :=
    (collage_shadow14 G X U V s.1;fun p h u a =>
      match_image (collage_shadow14 G X (below p) (box p)) (collage_res14 G X (face u) a s.1)
        (collage_const14 G X (below p) (box p)) (shadow_res14 G X (face u) a (collage_shadow14 G X U V s.1))
        (shadow_const14 G X (below p) (box p)) (project_restriction14 U V p u a s.1)
        (project_origin14 G X (below p) (box p)) (s.2 p h u a)).
  Definition collage_target15 U V (s : collage15 U V) : collage0 G X U V :=
    collage_target14 G X U V s.1.
End Rank15.
