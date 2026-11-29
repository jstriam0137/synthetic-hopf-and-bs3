(** Extract the source component of the two-zone carrier by an equivalence.
    The forward map repeats each ordinary cell over all target inclusions.
    Those inclusion types are hProps inhabited by the given arithmetic image. *)
From SyntheticHopf Require Import Carriers.Collage15 Cochains.SourceComparison8 Carriers.OctonionCarrierCore Carriers.CarrierRestrictionData2 Cochains.SourceCells.
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.RegionCovers.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Lift.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D) (X : Type0).
  Local Notation pr := (coll_pr G).
  Local Notation le := (coll_le G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Local Notation box := (coll_target G).
  Local Notation below := (proper_region pr).
  Context (ident : forall p, le p p)
    (inside : forall q p, pr q p -> region_inclusion (box q) (box p)).
  Local Notation prev_lift := (shadow_lift8 G X).
  Local Notation prev_equiv := (shadow_lift_equiv8 G X ident inside).

  Definition shadow_lift9 U V (s : cochain9 pr le w rk U X) : shadow9 G X U V :=
    (prev_lift U V s.1; fun p h u _ =>
      ((s.2 p h u).1; ap (prev_lift (below p) (box p)) (s.2 p h u).2)).
  Definition shadow_lift_equiv9 U V (image : CarrierImage (coll_tl G) box U V) :
    IsEquiv (shadow_lift9 U V).
  Proof.
    pose (prev := Build_Equiv _ _ (prev_lift U V) (prev_equiv U V image)).
    pose (fields := fun s : cochain8 pr le w rk U X => shadow_cell_fields (fun p => rk p = 8%nat) (certificate le U)
      (fun p => region_inclusion (box p) V) _ _ (fun p u =>
        contr_inhabited_hprop _ (image p (u p (ident p))))
      (fun p h u => shadow_cell_equiv
        (Build_Equiv _ _ (prev_lift (below p) (box p))
          (prev_equiv (below p) (box p) (inside_image pr (coll_tl G) box inside p)))
        (res8 pr le w rk (include_faces pr le w u) s)
        (@const8 C pr le w rk (below p) X))).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Defined.

  Definition shadow_lift10 U V (s : cochain10 pr le w rk U X) : shadow10 G X U V :=
    (shadow_lift9 U V s.1; fun p h u _ =>
      ((s.2 p h u).1; ap (shadow_lift9 (below p) (box p)) (s.2 p h u).2)).
  Definition shadow_lift_equiv10 U V (image : CarrierImage (coll_tl G) box U V) :
    IsEquiv (shadow_lift10 U V).
  Proof.
    pose (prev := Build_Equiv _ _ (shadow_lift9 U V) (shadow_lift_equiv9 U V image)).
    pose (fields := fun s : cochain9 pr le w rk U X => shadow_cell_fields (fun p => rk p = 9%nat) (certificate le U)
      (fun p => region_inclusion (box p) V) _ _ (fun p u =>
        contr_inhabited_hprop _ (image p (u p (ident p))))
      (fun p h u => shadow_cell_equiv
        (Build_Equiv _ _ (shadow_lift9 (below p) (box p))
          (shadow_lift_equiv9 (below p) (box p) (inside_image pr (coll_tl G) box inside p)))
        (res9 pr le w rk (include_faces pr le w u) s)
        (@const9 C pr le w rk (below p) X))).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Defined.

  Definition shadow_lift11 U V (s : cochain11 pr le w rk U X) : shadow11 G X U V :=
    (shadow_lift10 U V s.1; fun p h u _ =>
      ((s.2 p h u).1; ap (shadow_lift10 (below p) (box p)) (s.2 p h u).2)).
  Definition shadow_lift_equiv11 U V (image : CarrierImage (coll_tl G) box U V) :
    IsEquiv (shadow_lift11 U V).
  Proof.
    pose (prev := Build_Equiv _ _ (shadow_lift10 U V) (shadow_lift_equiv10 U V image)).
    pose (fields := fun s : cochain10 pr le w rk U X => shadow_cell_fields (fun p => rk p = 10%nat) (certificate le U)
      (fun p => region_inclusion (box p) V) _ _ (fun p u =>
        contr_inhabited_hprop _ (image p (u p (ident p))))
      (fun p h u => shadow_cell_equiv
        (Build_Equiv _ _ (shadow_lift10 (below p) (box p))
          (shadow_lift_equiv10 (below p) (box p) (inside_image pr (coll_tl G) box inside p)))
        (res10 pr le w rk (include_faces pr le w u) s)
        (@const10 C pr le w rk (below p) X))).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Defined.

  Definition shadow_lift12 U V (s : cochain12 pr le w rk U X) : shadow12 G X U V :=
    (shadow_lift11 U V s.1; fun p h u _ =>
      ((s.2 p h u).1; ap (shadow_lift11 (below p) (box p)) (s.2 p h u).2)).
  Definition shadow_lift_equiv12 U V (image : CarrierImage (coll_tl G) box U V) :
    IsEquiv (shadow_lift12 U V).
  Proof.
    pose (prev := Build_Equiv _ _ (shadow_lift11 U V) (shadow_lift_equiv11 U V image)).
    pose (fields := fun s : cochain11 pr le w rk U X => shadow_cell_fields (fun p => rk p = 11%nat) (certificate le U)
      (fun p => region_inclusion (box p) V) _ _ (fun p u =>
        contr_inhabited_hprop _ (image p (u p (ident p))))
      (fun p h u => shadow_cell_equiv
        (Build_Equiv _ _ (shadow_lift11 (below p) (box p))
          (shadow_lift_equiv11 (below p) (box p) (inside_image pr (coll_tl G) box inside p)))
        (res11 pr le w rk (include_faces pr le w u) s)
        (@const11 C pr le w rk (below p) X))).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Defined.

End Lift.
