(** Each stage applies the same contractible-fibre argument to its predecessor. *)
From HoTT Require Import Basics Types HFiber.
From SyntheticHopf Require Export Carriers.Collage7 Carriers.CollageInversion3.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Rank4.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv4 U V : IsEquiv (collage_target4 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target3 G X U V) (collage_target_equiv3 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const3 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target3 G X (below p) (box p))
      (collage_const3 G X (below p) (box p)) (collage_target_equiv3 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 3%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage3 G X (below p) (box p))
      (fun p => collage_const3 G X (below p) (box p)) good
      (fun p u a => collage_res3 G X (face u) a)).
  Qed.
End Rank4.
Section Rank5.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv5 U V : IsEquiv (collage_target5 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target4 G X U V) (collage_target_equiv4 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const4 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target4 G X (below p) (box p))
      (collage_const4 G X (below p) (box p)) (collage_target_equiv4 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 4%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage4 G X (below p) (box p))
      (fun p => collage_const4 G X (below p) (box p)) good
      (fun p u a => collage_res4 G X (face u) a)).
  Qed.
End Rank5.
Section Rank6.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv6 U V : IsEquiv (collage_target6 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target5 G X U V) (collage_target_equiv5 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const5 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target5 G X (below p) (box p))
      (collage_const5 G X (below p) (box p)) (collage_target_equiv5 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 5%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage5 G X (below p) (box p))
      (fun p => collage_const5 G X (below p) (box p)) good
      (fun p u a => collage_res5 G X (face u) a)).
  Qed.
End Rank6.
Section Rank7.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv7 U V : IsEquiv (collage_target7 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target6 G X U V) (collage_target_equiv6 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const6 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target6 G X (below p) (box p))
      (collage_const6 G X (below p) (box p)) (collage_target_equiv6 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 6%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage6 G X (below p) (box p))
      (fun p => collage_const6 G X (below p) (box p)) good
      (fun p u a => collage_res6 G X (face u) a)).
  Qed.
End Rank7.
