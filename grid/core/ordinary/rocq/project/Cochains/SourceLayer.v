(** A cochain cell has a redundant target-inclusion coordinate in its shadow. *)
From SyntheticHopf Require Import Carriers.CollageBase Cochains.SourceExtension.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Layer.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).

  Definition source_layer (n : nat) (S : Reg -> Type0) (B : Reg -> Target -> Type0)
    (cut : forall (U W : Reg), (forall p, U p -> W p) -> S W -> S U)
    (res : forall (U W : Reg) (A V : Target), (forall p, U p -> W p) -> region_inclusion A V -> B W V -> B U A)
    (constant : forall U, X -> S U) (origin : forall U V, X -> B U V)
    (lift : forall U V, S U -> B U V)
    (preserve_cut : forall U V p (u : cert U p) a (s : S U),
      lift (below p) (box p) (cut _ _ (face u) s) = res _ _ _ _ (face u) a (lift U V s))
    (preserve_point : forall U V x, lift U V (constant U x) = origin U V x)
    (U : Reg) (V : Target) : MatchingExtension C X :=
    {| source_base := S U; target_base := B U V;
       src_face := fun p => S (below p); dst_face := fun p => B (below p) (box p);
       grade := fun p => coll_rank G p = n; member := cert U;
       extra := fun p => region_inclusion (box p) V;
       compare_base := lift U V; compare_face := fun p => lift (below p) (box p);
       src_cut := fun p u => cut _ _ (face u);
       dst_cut := fun p u => res _ _ _ _ (face u);
       src_point := fun p => constant (below p);
       dst_point := fun p => origin (below p) (box p);
       compare_cut := preserve_cut U V;
       compare_point := fun p => preserve_point (below p) (box p) |}.
End Layer.
