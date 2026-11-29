(** Each stage applies the same contractible-fibre argument to its predecessor. *)
From HoTT Require Import Basics Types HFiber.
From SyntheticHopf Require Export Carriers.Collage15 Carriers.CollageInversion7.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Rank8.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv8 U V : IsEquiv (collage_target8 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target7 G X U V) (collage_target_equiv7 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const7 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target7 G X (below p) (box p))
      (collage_const7 G X (below p) (box p)) (collage_target_equiv7 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 7%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage7 G X (below p) (box p))
      (fun p => collage_const7 G X (below p) (box p)) good
      (fun p u a => collage_res7 G X (face u) a)).
  Qed.
End Rank8.
Section Rank9.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv9 U V : IsEquiv (collage_target9 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target8 G X U V) (collage_target_equiv8 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const8 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target8 G X (below p) (box p))
      (collage_const8 G X (below p) (box p)) (collage_target_equiv8 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 8%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage8 G X (below p) (box p))
      (fun p => collage_const8 G X (below p) (box p)) good
      (fun p u a => collage_res8 G X (face u) a)).
  Qed.
End Rank9.
Section Rank10.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv10 U V : IsEquiv (collage_target10 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target9 G X U V) (collage_target_equiv9 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const9 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target9 G X (below p) (box p))
      (collage_const9 G X (below p) (box p)) (collage_target_equiv9 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 9%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage9 G X (below p) (box p))
      (fun p => collage_const9 G X (below p) (box p)) good
      (fun p u a => collage_res9 G X (face u) a)).
  Qed.
End Rank10.
Section Rank11.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv11 U V : IsEquiv (collage_target11 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target10 G X U V) (collage_target_equiv10 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const10 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target10 G X (below p) (box p))
      (collage_const10 G X (below p) (box p)) (collage_target_equiv10 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 10%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage10 G X (below p) (box p))
      (fun p => collage_const10 G X (below p) (box p)) good
      (fun p u a => collage_res10 G X (face u) a)).
  Qed.
End Rank11.
Section Rank12.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv12 U V : IsEquiv (collage_target12 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target11 G X U V) (collage_target_equiv11 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const11 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target11 G X (below p) (box p))
      (collage_const11 G X (below p) (box p)) (collage_target_equiv11 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 11%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage11 G X (below p) (box p))
      (fun p => collage_const11 G X (below p) (box p)) good
      (fun p u a => collage_res11 G X (face u) a)).
  Qed.
End Rank12.
Section Rank13.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv13 U V : IsEquiv (collage_target13 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target12 G X U V) (collage_target_equiv12 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const12 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target12 G X (below p) (box p))
      (collage_const12 G X (below p) (box p)) (collage_target_equiv12 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 12%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage12 G X (below p) (box p))
      (fun p => collage_const12 G X (below p) (box p)) good
      (fun p u a => collage_res12 G X (face u) a)).
  Qed.
End Rank13.
Section Rank14.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv14 U V : IsEquiv (collage_target14 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target13 G X U V) (collage_target_equiv13 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const13 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target13 G X (below p) (box p))
      (collage_const13 G X (below p) (box p)) (collage_target_equiv13 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 13%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage13 G X (below p) (box p))
      (fun p => collage_const13 G X (below p) (box p)) good
      (fun p u a => collage_res13 G X (face u) a)).
  Qed.
End Rank14.
Section Rank15.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv15 U V : IsEquiv (collage_target15 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target14 G X U V) (collage_target_equiv14 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const14 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target14 G X (below p) (box p))
      (collage_const14 G X (below p) (box p)) (collage_target_equiv14 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 14%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage14 G X (below p) (box p))
      (fun p => collage_const14 G X (below p) (box p)) good
      (fun p u a => collage_res14 G X (face u) a)).
  Qed.
End Rank15.
