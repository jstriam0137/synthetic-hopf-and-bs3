(** Two genuine fillings of nested carrier boxes produce equal source
    sections. The matching relation retains the entire boundary at each cell. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Carriers.JointSource8 Carriers.JointMaps8 Carriers.JointComparisons8
  Carriers.JointComparisons3 Carriers.JointInversion8 Carriers.JointInversion3 Cochains.SourceComparison8
  Carriers.Collage15 Cochains.RelationPaths Carriers.CarrierRestrictionData2 Cochains.CochainMatching Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Refinement.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (B:C -> DecidableRegion (coll_tl G)) (X:Type0).
  Local Notation K := (coll_rebox G B).
  Local Notation T := (coll_target G).
  Local Notation order := (coll_le G).
  Local Notation src := (coll_pr G).
  Local Notation below := (proper_region src).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Context (ident:forall p,order p p)
    (it:forall q p,src q p -> region_inclusion (T q) (T p))
    (ib:forall q p,src q p -> region_inclusion (B q) (B p))
    (U:C->Type0) (V W:DecidableRegion (coll_tl G))
    (i:CarrierImage (coll_tl G) T U V) (j:CarrierImage (coll_tl G) B U W)
    (good:forall p,U p -> forall x y:X, IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)).
  Definition joint_carried8 (s t:cochain8 src order w rk U X) (f:collage8 G X U V) (g:collage8 K X U W)
    (sl:shadow_lift8 G X U V s = collage_shadow8 G X U V f)
    (tl:shadow_lift8 K X U W t = collage_shadow8 K X U W g)
    (seed:joint0 G B X U V W (collage_target8 G X U V f) (collage_target8 K X U W g)) : s=t.
  Proof.
    pose (z := equiv_inverse (Build_Equiv _ _ _ (joint_base_equiv8 G B X ident U V W f g good)) seed).
    pose (h := transport_two (parallel8 G B X U V W) sl^ tl^ (forget_joint8 G B X U V W f g z)).
    pose (r := equiv_inverse (Build_Equiv _ _ _ (repeat_joint_equiv8 G B X ident it ib U V W i j s t)) h).
    exact (decode_relation (rel8 src order w rk U (@paths@{Set} X))
      (functional8 src order w rk (@paths@{Set} X) (fun a => contr_basedpaths a) U)
      (reflexive8 src order w rk U s) r).
  Qed.
End Refinement.
