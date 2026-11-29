(** A source-rank extension has contractible fibres when its cell's
    lower collage has an invertible constant. Target projection then
    remains an equivalence. *)
From HoTT Require Import Basics Types HFiber.
From SyntheticHopf Require Export Carriers.Collage3.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Definition collage_reverse_fibre {X B : Type} (f : X -> B) (e : IsEquiv f) (b : B) :
  Contr {x : X & b = f x} := @contr_equiv' (hfiber f b) _
    (equiv_functor_sigma_id (fun x => equiv_path_inverse _ _)) (@contr_map_isequiv _ _ f e b).
Definition collage_layer_pr1 `{Funext} {C S X : Type0} (rank cells labels room : C -> Type0)
  (constant : forall p, X -> room p) (good : forall p, IsEquiv (constant p))
  (face : forall p, cells p -> labels p -> S -> room p) :
  IsEquiv (@pr1 S (fun s => forall p, rank p -> forall (u : cells p) (a : labels p),
    {x : X & face p u a s = constant p x})).
Proof.
  refine (@isequiv_pr1_contr _ _ _). intro s.
  exact (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun h =>
    @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      collage_reverse_fibre (constant p) (good p) (face p u a s)))))).
Defined.
Section Rank1.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv1 U V : IsEquiv (collage_target1 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target0 G X U V) (isequiv_idmap _)).
    assert (good : forall p, IsEquiv (collage_const0 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target0 G X (below p) (box p))
      (collage_const0 G X (below p) (box p)) (isequiv_idmap _) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 0%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage0 G X (below p) (box p))
      (fun p => collage_const0 G X (below p) (box p)) good
      (fun p u a => collage_res0 G X (face u) a)).
  Qed.
End Rank1.
Section Rank2.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv2 U V : IsEquiv (collage_target2 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target1 G X U V) (collage_target_equiv1 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const1 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target1 G X (below p) (box p))
      (collage_const1 G X (below p) (box p)) (collage_target_equiv1 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 1%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage1 G X (below p) (box p))
      (fun p => collage_const1 G X (below p) (box p)) good
      (fun p u a => collage_res1 G X (face u) a)).
  Qed.
End Rank2.
Section Rank3.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0)
    (solid : forall p, IsEquiv (@const17 D (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G)
      (region_member (coll_target G p)) X)).
  Local Notation below := (proper_region (coll_pr G)).
  Local Notation box := (coll_target G).
  Local Notation cert := (certificate (coll_le G)).
  Local Notation face u := (include_faces (coll_pr G) (coll_le G) (coll_weak G) u).
  Definition collage_target_equiv3 U V : IsEquiv (collage_target3 G X U V).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (collage_target2 G X U V) (collage_target_equiv2 G X solid U V)).
    assert (good : forall p, IsEquiv (collage_const2 G X (below p) (box p))).
    { intro p. exact (@cancelL_isequiv _ _ _ (collage_target2 G X (below p) (box p))
      (collage_const2 G X (below p) (box p)) (collage_target_equiv2 G X solid (below p) (box p)) (solid p)). }
    exact (collage_layer_pr1 (fun p => coll_rank G p = 2%nat) (cert U)
      (fun p => region_inclusion (box p) V) (fun p => collage2 G X (below p) (box p))
      (fun p => collage_const2 G X (below p) (box p)) good
      (fun p u a => collage_res2 G X (face u) a)).
  Qed.
End Rank3.
