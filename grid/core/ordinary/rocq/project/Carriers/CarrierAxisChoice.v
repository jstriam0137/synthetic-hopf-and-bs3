(** Choose the ordinary source section and both triangle witnesses for an
    actual target section at the full height of either unit axis. *)
From SyntheticHopf Require Import Carriers.CollageInversion15 Cochains.SourceComparison8 Carriers.CarrierRestrictionData2
  Carriers.JointComparisons3 Cochains.GradedSections.
From HoTT Require Import Basics Types.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Choice.
  Context `{Funext} {C D:Type0} (G:CollageGeometry C D) (X:Type0).
  Local Notation src := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation T := (coll_target G).
  Context (ident:forall p,le p p) (inc:forall q p,src q p->region_inclusion (T q) (T p))
    (solid:forall p, IsEquiv (collage_const0 G X (proper_region src p) (T p)))
    (U:C->Type0) (V:DecidableRegion (coll_tl G)) (i:CarrierImage (coll_tl G) T U V)
    (s:collage0 G X U V).
  Local Notation te := (Build_Equiv _ _ _ (collage_target_equiv8 G X solid U V)).
  Local Notation se := (Build_Equiv _ _ _ (shadow_lift_equiv8 G X ident inc U V i)).
  Definition carrier_fill8 : collage8 G X U V := te^-1 s.
  Definition carrier_value8 : cochain8 src le w rk U X := se^-1 (collage_shadow8 G X U V carrier_fill8).
  Definition carrier_hit8 : collage_target8 G X U V carrier_fill8 = s := eisretr te s.
  Definition carrier_link8 : shadow_lift8 G X U V carrier_value8 = collage_shadow8 G X U V carrier_fill8 :=
    eisretr se (collage_shadow8 G X U V carrier_fill8).
End Choice.
