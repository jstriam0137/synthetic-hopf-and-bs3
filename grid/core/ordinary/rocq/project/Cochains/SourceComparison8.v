(** Extract the source component of the two-zone carrier by an equivalence.
    The forward map repeats each ordinary cell over all target inclusions.
    Those inclusion types are hProps inhabited by the given arithmetic image. *)
From SyntheticHopf Require Import Carriers.Collage15 Cochains.SourceComparison7 Carriers.OctonionCarrierCore Carriers.CarrierRestrictionData2 Cochains.SourceCells.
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
  Local Notation prev_lift := (shadow_lift7 G X).
  Local Notation prev_equiv := (shadow_lift_equiv7 G X ident inside).

  Definition shadow_lift8 U V (s : cochain8 pr le w rk U X) : shadow8 G X U V :=
    (prev_lift U V s.1; fun p h u _ =>
      ((s.2 p h u).1; ap (prev_lift (below p) (box p)) (s.2 p h u).2)).
  Definition shadow_lift_equiv8 U V (image : CarrierImage (coll_tl G) box U V) :
    IsEquiv (shadow_lift8 U V).
  Proof.
    pose (prev := Build_Equiv _ _ (prev_lift U V) (prev_equiv U V image)).
    pose (fields := fun s : cochain7 pr le w rk U X => shadow_cell_fields (fun p => rk p = 7%nat) (certificate le U)
      (fun p => region_inclusion (box p) V) _ _ (fun p u =>
        contr_inhabited_hprop _ (image p (u p (ident p))))
      (fun p h u => shadow_cell_equiv
        (Build_Equiv _ _ (prev_lift (below p) (box p))
          (prev_equiv (below p) (box p) (inside_image pr (coll_tl G) box inside p)))
        (res7 pr le w rk (include_faces pr le w u) s)
        (@const7 C pr le w rk (below p) X))).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Defined.

End Lift.
