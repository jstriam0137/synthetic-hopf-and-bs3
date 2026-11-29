From SyntheticHopf Require Import Carriers.JointInversion3 Carriers.JointComparisons8 Carriers.JointComparisons3 Carriers.Collage15 Carriers.CollageBase Cochains.SourceComparison3 Carriers.CollageInversion3.
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.CochainMatching Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Pair.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (B : C -> DecidableRegion (coll_tl G)) (X : Type0).
  Local Notation K := (coll_rebox G B).
  Local Notation T := (coll_target G).
  Local Notation Reg := (C -> Type0).
  Local Notation Amb := (DecidableRegion (coll_tl G)).
  Local Notation src := (coll_pr G).
  Local Notation order := (coll_le G).
  Local Notation below := (proper_region src).
  Local Notation face u := (include_faces src order (coll_weak G) u).
  Local Notation cert := (certificate order).
  Local Notation tr := (coll_tf G).
  Local Notation tl := (coll_tl G).
  Local Notation tw := (coll_tw G).
  Local Notation dim := (coll_dim G).
  Local Notation both V W := (fun p => (region_member V p * region_member W p)%type).
  Local Notation left V W := (fun (p:D) (v:both V W p) => fst v).
  Local Notation right V W := (fun (p:D) (v:both V W p) => snd v).
  Context (identity : forall p, order p p).
  Definition joint_base4 U V W s t (z:joint4 G B X U V W s t) :=
    joint_base3 G B X U V W s.1 t.1 z.1.
  Definition joint_base_equiv4 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base4 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base3 G B X U V W s.1 t.1)
      (joint_base_equiv3 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const3 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base3 G B X (below p) (T p) (B p)
      (collage_const3 G X (below p) (T p) x) (collage_const3 K X (below p) (B p) y))
      (@joint_const3 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv3 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
  Definition joint_base5 U V W s t (z:joint5 G B X U V W s t) :=
    joint_base4 U V W s.1 t.1 z.1.
  Definition joint_base_equiv5 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base5 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base4 U V W s.1 t.1)
      (joint_base_equiv4 U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const4 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base4 (below p) (T p) (B p)
      (collage_const4 G X (below p) (T p) x) (collage_const4 K X (below p) (B p) y))
      (@joint_const4 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv4 (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
  Definition joint_base6 U V W s t (z:joint6 G B X U V W s t) :=
    joint_base5 U V W s.1 t.1 z.1.
  Definition joint_base_equiv6 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base6 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base5 U V W s.1 t.1)
      (joint_base_equiv5 U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const5 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base5 (below p) (T p) (B p)
      (collage_const5 G X (below p) (T p) x) (collage_const5 K X (below p) (B p) y))
      (@joint_const5 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv5 (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
  Definition joint_base7 U V W s t (z:joint7 G B X U V W s t) :=
    joint_base6 U V W s.1 t.1 z.1.
  Definition joint_base_equiv7 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base7 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base6 U V W s.1 t.1)
      (joint_base_equiv6 U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const6 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base6 (below p) (T p) (B p)
      (collage_const6 G X (below p) (T p) x) (collage_const6 K X (below p) (B p) y))
      (@joint_const6 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv6 (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
  Definition joint_base8 U V W s t (z:joint8 G B X U V W s t) :=
    joint_base7 U V W s.1 t.1 z.1.
  Definition joint_base_equiv8 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base8 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base7 U V W s.1 t.1)
      (joint_base_equiv7 U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const7 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base7 (below p) (T p) (B p)
      (collage_const7 G X (below p) (T p) x) (collage_const7 K X (below p) (B p) y))
      (@joint_const7 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv7 (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End Pair.
