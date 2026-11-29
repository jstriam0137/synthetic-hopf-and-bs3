(** Evaluation of the collage reader at a source vertex, for any
    coefficient and every certified target vertex in its actual box. *)
From SyntheticHopf Require Import Carriers.CollageVertex Carriers.CollageInversion15 Cochains.SourceComparison15
  Carriers.CarrierRestrictionData2 Carriers.OctonionCarrierCore.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Vertex.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (ident : forall p, coll_le G p p)
    (inside : forall q p, coll_pr G q p -> region_inclusion (coll_target G q) (coll_target G p))
    (solid : forall p, IsEquiv@{Set Set} (@const17@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
       (region_member (coll_target G p)) X)).
  Context (U : C -> Type0) (V : DecidableRegion (coll_tl G))
    (img : CarrierImage (coll_tl G) (coll_target G) U V).
  Local Notation see := (Build_Equiv@{Set Set} _ _ (shadow_lift15@{Set Set Set Set Set Set} G X U V) (shadow_lift_equiv15@{Set Set Set Set Set Set} G X ident inside U V img)).
  Local Notation back := (Build_Equiv@{Set Set} _ _ (collage_target15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V) (collage_target_equiv15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X solid U V)).
  Context p (r : coll_rank G p = 0%nat) (u : certificate@{Set Set Set Set} (coll_le G) U p)
    (a : region_inclusion (coll_target G p) V)
    t (d : coll_dim G t = 0%nat) (w : certificate@{Set Set Set Set} (coll_tl G) (region_member (coll_target G p)) t).
  Local Notation shadowv := (collage_shadow_vertex@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V p r u a).
  Local Notation sv := (collage_native_vertex15@{Set Set Set Set Set} (coll_pr G) (coll_le G) (coll_weak G) (coll_rank G) U X p r u).
  Local Notation tv := (collage_native_vertex17@{Set Set Set Set Set Set Set Set Set Set Set Set} (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
    (region_member V) X t d (map_certificate@{Set Set Set Set Set} (coll_tl G) a w)).
  Definition collage_shadow_lift_vertex (s : cochain15@{Set Set Set Set Set} (coll_pr G) (coll_le G) (coll_weak G) (coll_rank G) U X) :
    shadowv (shadow_lift15@{Set Set Set Set Set Set} G X U V s) = sv s := idpath.
  Local Opaque shadow_lift15 collage_shadow15 collage_target15 collage_shadow_vertex collage_native_vertex15 collage_native_vertex17.
  Definition collage_read_vertex (s : collage0@{Set Set Set Set Set Set Set Set Set Set Set} G X U V) :
    sv (see^-1 (collage_shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V (back^-1 s))) = tv s.
  Proof.
    pose (e := back^-1 s).
    exact ((collage_shadow_lift_vertex (see^-1 (collage_shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V e)))^
      @ ap@{Set Set} shadowv (eisretr@{Set Set} see (collage_shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V e))
      @ collage_vertex_observation@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} G X U V p r u a t d w e @ ap@{Set Set} tv (eisretr@{Set Set} back s)).
  Defined.
End Vertex.
