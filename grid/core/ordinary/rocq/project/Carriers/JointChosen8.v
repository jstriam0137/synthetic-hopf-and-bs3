From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Geometry.SmallCollage Carriers.CarrierAxisChoice Carriers.JointEvaluation8 Carriers.JointComparisons3
  Cochains.SourceComparison8 Carriers.CarrierRestrictionData2 Carriers.Collage15 Carriers.CollageBase Cochains.CochainMatching Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Compare.
  Context `{Funext} {C D:Type0} (G:CollageGeometry C D) (B:C->DecidableRegion (coll_tl G)) (X:Type0).
  Local Notation T := (coll_target G).
  Local Notation K := (coll_rebox G B).
  Local Notation P := (coll_pr G).
  Local Notation F := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation below := (tiny_proper_region P).
  Context (idp:forall p,F p p)
    (it:forall q p,P q p -> region_inclusion (T q) (T p))
    (ib:forall q p,P q p -> region_inclusion (B q) (B p))
    (solid:forall p,IsEquiv (tiny_collage_const0 K X (below p) (B p)))
    (U:C->Type0) (V:DecidableRegion (coll_tl G))
    (i:CarrierImage (coll_tl G) T U V) (j:CarrierImage (coll_tl G) B U V)
    (good:forall p,U p -> forall x y:X, IsEquiv (@tiny_joint_const0 _ _ G B X (below p) (T p) (B p) x y)).
  Local Opaque carrier_fill8 carrier_value8 collage_shadow8 shadow_lift8 collage_target8.
  Definition compare_with_chosen8 (s:tiny_collage0 G X U V) (seed:tiny_joint0 G B X U V V s s)
    (v:tiny_cochain8 P F w rk U X) (e:tiny_collage8 G X U V)
    (link:tiny_shadow_lift8 G X U V v = tiny_collage_shadow8 G X U V e)
    (hit:tiny_collage_target8 G X U V e=s) :
    v = tiny_carrier_value8 K X idp ib solid U V j s.
  Proof.
    exact (tiny_joint_carried8 G B X idp it ib U V V i j good v
      (tiny_carrier_value8 K X idp ib solid U V j s) e (tiny_carrier_fill8 K X solid U V s)
      link (tiny_carrier_link8 K X idp ib solid U V j s)
      (tiny_transport_two (tiny_joint0 G B X U V V) hit^ (tiny_carrier_hit8 K X solid U V s)^ seed)).
  Qed.
End Compare.
