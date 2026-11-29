From SyntheticHopf Require Import Carriers.JointComparisons3 Carriers.Collage3 Carriers.CollageBase Cochains.SourceComparison3 Carriers.CollageInversion3.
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
  Definition joint_base0 U V W s t (z:joint0 G B X U V W s t) := z.
  Definition joint_base_equiv0 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base0 U V W s t) := isequiv_idmap _.
  Definition joint_base1 U V W s t (z:joint1 G B X U V W s t) :=
    joint_base0 U V W s.1 t.1 z.1.
  Definition joint_base_equiv1 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base1 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base0 U V W s.1 t.1)
      (joint_base_equiv0 U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const0 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base0 (below p) (T p) (B p)
      (collage_const0 G X (below p) (T p) x) (collage_const0 K X (below p) (B p) y))
      (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv0 (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
  Definition joint_base2 U V W s t (z:joint2 G B X U V W s t) :=
    joint_base1 U V W s.1 t.1 z.1.
  Definition joint_base_equiv2 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base2 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base1 U V W s.1 t.1)
      (joint_base_equiv1 U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const1 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base1 (below p) (T p) (B p)
      (collage_const1 G X (below p) (T p) x) (collage_const1 K X (below p) (B p) y))
      (@joint_const1 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv1 (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
  Definition joint_base3 U V W s t (z:joint3 G B X U V W s t) :=
    joint_base2 U V W s.1 t.1 z.1.
  Definition joint_base_equiv3 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base3 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base2 U V W s.1 t.1)
      (joint_base_equiv2 U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const2 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base2 (below p) (T p) (B p)
      (collage_const2 G X (below p) (T p) x) (collage_const2 K X (below p) (B p) y))
      (@joint_const2 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv2 (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End Pair.
