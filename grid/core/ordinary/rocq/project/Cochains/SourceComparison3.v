(** Extract the source component of the two-zone carrier by an equivalence.
    The forward map repeats each ordinary cell over all target inclusions.
    Those inclusion types are hProps inhabited by the given arithmetic image. *)
From SyntheticHopf Require Import Carriers.Collage3 Carriers.CarrierRestrictionData2 Cochains.SourceCells.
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
  Definition shadow_lift0 U V (s : @cochain0 C U X) : shadow0 G X U V := s.
  Definition shadow_lift_equiv0 U V (i : CarrierImage (coll_tl G) box U V) :
    IsEquiv (shadow_lift0 U V) := isequiv_idmap Unit.

  Definition shadow_lift1 U V (s : cochain1 pr le w rk U X) : shadow1 G X U V :=
    (shadow_lift0 U V s.1; fun p h u _ =>
      ((s.2 p h u).1; ap (shadow_lift0 (below p) (box p)) (s.2 p h u).2)).
  Definition shadow_lift_equiv1 U V (image : CarrierImage (coll_tl G) box U V) :
    IsEquiv (shadow_lift1 U V).
  Proof.
    pose (prev := Build_Equiv _ _ (shadow_lift0 U V) (shadow_lift_equiv0 U V image)).
    pose (fields := fun s : @cochain0 C U X => shadow_cell_fields (fun p => rk p = 0%nat) (certificate le U)
      (fun p => region_inclusion (box p) V) _ _ (fun p u =>
        contr_inhabited_hprop _ (image p (u p (ident p))))
      (fun p h u => shadow_cell_equiv
        (Build_Equiv _ _ (shadow_lift0 (below p) (box p))
          (shadow_lift_equiv0 (below p) (box p) (inside_image pr (coll_tl G) box inside p)))
        (@res0 C (below p) U (include_faces pr le w u) X s)
        (@const0 C (below p) X))).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Defined.


  Definition shadow_lift2 U V (s : cochain2 pr le w rk U X) : shadow2 G X U V :=
    (shadow_lift1 U V s.1; fun p h u _ =>
      ((s.2 p h u).1; ap (shadow_lift1 (below p) (box p)) (s.2 p h u).2)).
  Definition shadow_lift_equiv2 U V (image : CarrierImage (coll_tl G) box U V) :
    IsEquiv (shadow_lift2 U V).
  Proof.
    pose (prev := Build_Equiv _ _ (shadow_lift1 U V) (shadow_lift_equiv1 U V image)).
    pose (fields := fun s : cochain1 pr le w rk U X => shadow_cell_fields (fun p => rk p = 1%nat) (certificate le U)
      (fun p => region_inclusion (box p) V) _ _ (fun p u =>
        contr_inhabited_hprop _ (image p (u p (ident p))))
      (fun p h u => shadow_cell_equiv
        (Build_Equiv _ _ (shadow_lift1 (below p) (box p))
          (shadow_lift_equiv1 (below p) (box p) (inside_image pr (coll_tl G) box inside p)))
        (res1 pr le w rk (include_faces pr le w u) s)
        (@const1 C pr le w rk (below p) X))).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Defined.


  Definition shadow_lift3 U V (s : cochain3 pr le w rk U X) : shadow3 G X U V :=
    (shadow_lift2 U V s.1; fun p h u _ =>
      ((s.2 p h u).1; ap (shadow_lift2 (below p) (box p)) (s.2 p h u).2)).
  Definition shadow_lift_equiv3 U V (image : CarrierImage (coll_tl G) box U V) :
    IsEquiv (shadow_lift3 U V).
  Proof.
    pose (prev := Build_Equiv _ _ (shadow_lift2 U V) (shadow_lift_equiv2 U V image)).
    pose (fields := fun s : cochain2 pr le w rk U X => shadow_cell_fields (fun p => rk p = 2%nat) (certificate le U)
      (fun p => region_inclusion (box p) V) _ _ (fun p u =>
        contr_inhabited_hprop _ (image p (u p (ident p))))
      (fun p h u => shadow_cell_equiv
        (Build_Equiv _ _ (shadow_lift2 (below p) (box p))
          (shadow_lift_equiv2 (below p) (box p) (inside_image pr (coll_tl G) box inside p)))
        (res2 pr le w rk (include_faces pr le w u) s)
        (@const2 C pr le w rk (below p) X))).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Defined.
End Lift.
