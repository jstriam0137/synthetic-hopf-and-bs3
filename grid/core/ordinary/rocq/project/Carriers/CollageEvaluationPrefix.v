(** The fifteen-stage reader exposes the very same eight lower stages
    used on a unit axis. Its full target and lower source images are explicit. *)
From SyntheticHopf Require Import Carriers.CollageValue15 Cochains.SourceComparison15 Carriers.CollageInversion15
  Cochains.SourceCells Carriers.CarrierRestrictionData2 Carriers.CollageSourceCut8 Geometry.SmallCollage
  Carriers.CollageBase Cochains.RegionCovers Cochains.GradedSections Carriers.OctonionCarrierCore.
From HoTT Require Import Basics Types.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Images.
  Local Notation grid_shadow15 := (shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_collage_shadow15 := (collage_shadow15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_collage_target15 := (collage_target15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_shadow_lift15 := (shadow_lift15@{Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_shadow_lift_equiv15 := (shadow_lift_equiv15@{Set Set Set Set Set Set}) (only parsing).
  Local Notation grid_collage_target_equiv15 := (collage_target_equiv15@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set}) (only parsing).
  Context `{Funext} {C D:Type0} (G:CollageGeometry C D) (X:Type0).
  Local Notation P := (coll_pr G).
  Local Notation F := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation T := (coll_target G).
  Context (ident:forall p,F p p) (inc:forall q p,P q p->region_inclusion (T q) (T p))
    (solid:forall p,IsEquiv (tiny_collage_const0 G X (tiny_proper_region P p) (T p)))
    (U:C->Type0) (V:DecidableRegion (coll_tl G)) (i:CarrierImage (coll_tl G) T U V)
    (t:tiny_collage0 G X U V).
  Local Notation te := (Build_Equiv _ _ (grid_collage_target15 G X U V) (grid_collage_target_equiv15 G X solid U V)).
  Local Notation se := (Build_Equiv _ _ (grid_shadow_lift15 G X U V) (grid_shadow_lift_equiv15 G X ident inc U V i)).
  Local Notation v := (collage_value15 G X ident inc solid U V i t).
  Definition filled_prefix8 : tiny_collage8 G X U V := (te^-1 t).1.1.1.1.1.1.1.
  Definition filled_prefix_target : tiny_collage_target8 G X U V filled_prefix8=t := eisretr te t.
  Definition filled_prefix_shadow :
    tiny_shadow_lift8 G X U V v.1.1.1.1.1.1.1 = tiny_collage_shadow8 G X U V filled_prefix8 :=
    ap (fun z:grid_shadow15 G X U V => z.1.1.1.1.1.1.1) (eisretr se (grid_collage_shadow15 G X U V (te^-1 t))).
End Images.
