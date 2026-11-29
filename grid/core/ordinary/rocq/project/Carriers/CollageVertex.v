(** The value chosen by a target extension at a source vertex may be
    read at every vertex of its certified output box. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Carriers.Collage15 Carriers.OctonionCarrierCore.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Definition collage_native_vertex15 {C : Type0} (pr le : C -> C -> Type0)
  (weak : forall p q, pr p q -> le p q) (rank : C -> nat) (U : C -> Type0)
  (X : Type0) p (r : rank p = 0%nat) (u : certificate le U p) (s : cochain15 pr le weak rank U X) : X :=
  (s.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r u).1.
Definition collage_native_vertex17 {C : Type0} (pr le : C -> C -> Type0)
  (weak : forall p q, pr p q -> le p q) (rank : C -> nat) (U : C -> Type0)
  (X : Type0) p (r : rank p = 0%nat) (u : certificate le U p) (s : cochain17 pr le weak rank U X) : X :=
  (s.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r u).1.
Section Vertex.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (U : C -> Type0) (V : DecidableRegion (coll_tl G)).
  Context (p : C) (r : coll_rank G p = 0%nat) (u : certificate (coll_le G) U p)
    (a : region_inclusion (coll_target G p) V).
  Definition collage_shadow_vertex (s : shadow15 G X U V) : X := (s.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r u a).1.
  Context (t : D) (d : coll_dim G t = 0%nat) (w : certificate (coll_tl G) (region_member (coll_target G p)) t).
  Local Notation vert := (collage_native_vertex17 (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)).
  Definition collage_vertex_observation (s : collage15 G X U V) :
    collage_shadow_vertex (collage_shadow15 G X U V s) =
      vert (region_member V) X t d (map_certificate (coll_tl G) a w) (collage_target15 G X U V s) :=
    (ap (vert (region_member (coll_target G p)) X t d w) (s.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r u a).2)^.
End Vertex.
