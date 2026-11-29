(** The two zones have a common source grading.  The target zone is
    the full native ordinary room, or the empty initial skeleton. *)
From HoTT Require Export Basics Types.
From SyntheticHopf Require Export Cochains.GradedSections Cochains.RegionCovers Cochains.SectionRestriction.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Record CollageGeometry (C D : Type0) := {
  coll_pr : C -> C -> Type0;
  coll_le : C -> C -> Type0;
  coll_weak : forall p q, coll_pr p q -> coll_le p q;
  coll_rank : C -> nat;
  coll_tf : D -> D -> Type0;
  coll_tl : D -> D -> Type0;
  coll_tw : forall p q, coll_tf p q -> coll_tl p q;
  coll_dim : D -> nat;
  coll_target : C -> DecidableRegion coll_tl
}.
Arguments coll_pr {_ _} _ _ _.
Arguments coll_le {_ _} _ _ _.
Arguments coll_weak {_ _} _ _ _ _.
Arguments coll_rank {_ _} _ _.
Arguments coll_tf {_ _} _ _ _.
Arguments coll_tl {_ _} _ _ _.
Arguments coll_tw {_ _} _ _ _ _.
Arguments coll_dim {_ _} _ _.
Arguments coll_target {_ _} _ _.
Definition collage0 {C D : Type0} (G : CollageGeometry C D) (X : Type0)
  (U : C -> Type0) (V : DecidableRegion (coll_tl G)) : Type0 :=
  region_sections17 (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G) X V.
Definition shadow0 {C D : Type0} (G : CollageGeometry C D) (X : Type0)
  (U : C -> Type0) (V : DecidableRegion (coll_tl G)) : Type0 := Unit.
Section Stages.
  Context {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation Reg := (C -> Type0).
  Local Notation Target := (DecidableRegion (coll_tl G)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation box := (coll_target G).
  Definition collage_res0 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : collage0 G X W B) : collage0 G X U A :=
    restrict_region_sections17 (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G) X j s.
  Definition shadow_res0 {U W : Reg} {A B : Target} (k : forall p, U p -> W p)
    (j : region_inclusion A B) (s : shadow0 G X W B) : shadow0 G X U A := tt.
  Definition collage_const0 U V (x : X) : collage0 G X U V :=
    @const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G) (region_member V) X x.
  Definition shadow_const0 U V (x : X) : shadow0 G X U V := tt.
  Definition collage_shadow0 U V (s : collage0 G X U V) : shadow0 G X U V := tt.
  Definition collage_target0 U V (s : collage0 G X U V) : collage0 G X U V := s.
End Stages.
