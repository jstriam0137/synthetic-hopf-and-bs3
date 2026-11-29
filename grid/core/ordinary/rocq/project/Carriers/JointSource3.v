From SyntheticHopf Require Import Carriers.JointComparisons3 Carriers.Collage3 Carriers.CollageBase Cochains.SourceComparison3 Carriers.JointMaps3 Carriers.CarrierRestrictionData2 Cochains.SourceCells.
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.CochainMatching Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Definition two_image_fields `{Funext} {P : Type} (R U I J:P->Type)
    (F F':forall p,R p -> U p -> Type)
    (li:forall p,U p -> Contr (I p)) (ri:forall p,U p -> Contr (J p))
    (e:forall p r u,F p r u <~> F' p r u) :
    (forall p r u,F p r u) <~> (forall p r u,I p -> J p -> F' p r u) :=
  equiv_functor_forall_id (fun p => equiv_functor_forall_id (fun r =>
    equiv_functor_forall_id (fun u => repeat_over_contr (li p u) oE repeat_over_contr (ri p u) oE e p r u))).
Definition match_domain {A B:Type} (_:A <~> B) := A.
Definition match_codomain {A B:Type} (_:A <~> B) := B.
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
  Context (ident:forall p, order p p)
    (it:forall q p,src q p -> region_inclusion (T q) (T p))
    (ib:forall q p,src q p -> region_inclusion (B q) (B p)).
  Local Notation pri := (coll_rank G).
  Local Notation w := (coll_weak G).
  Local Notation pos := (@paths@{Set} X).
  Definition repeat_joint_equiv0 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W) (s t:@cochain0 C U X) :
    IsEquiv (repeat_joint0 G B X U V W s t) := @isequiv_contr_contr Unit Unit _ _ _.
  Definition repeat_joint_equiv1 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain1 src order w pri U X) : IsEquiv (repeat_joint1 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv0 U V W i j s.1 t.1)).
    pose (cell := fun (z : @rel0 C X X U pos s.1 t.1) (p : C) (r : pri p = 0%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (@rel0 C X X (below p) pos) (parallel0 G B X (below p) (T p) (B p))
              (shadow_lift0 G X (below p) (T p)) (shadow_lift0 K X (below p) (B p))
              (repeat_joint0 G B X (below p) (T p) (B p))
              (repeat_joint_equiv0 (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr0 C X X (below p) U (face u) pos s.1 t.1 z)
              (@rc0 C X X (below p) pos _ _ v)))).
    pose (fields := fun z : @rel0 C X X U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 0%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
  Definition repeat_joint_equiv2 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain2 src order w pri U X) : IsEquiv (repeat_joint2 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv1 U V W i j s.1 t.1)).
    pose (cell := fun (z : rel1 src order w pri U pos s.1 t.1) (p : C) (r : pri p = 1%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (rel1 src order w pri (below p) pos) (parallel1 G B X (below p) (T p) (B p))
              (shadow_lift1 G X (below p) (T p)) (shadow_lift1 K X (below p) (B p))
              (repeat_joint1 G B X (below p) (T p) (B p))
              (repeat_joint_equiv1 (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr1 C src order w pri X X (below p) U (face u) pos s.1 t.1 z)
              (rc1 src order w pri (below p) pos v)))).
    pose (fields := fun z : rel1 src order w pri U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 1%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
  Definition repeat_joint_equiv3 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain3 src order w pri U X) : IsEquiv (repeat_joint3 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv2 U V W i j s.1 t.1)).
    pose (cell := fun (z : rel2 src order w pri U pos s.1 t.1) (p : C) (r : pri p = 2%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (rel2 src order w pri (below p) pos) (parallel2 G B X (below p) (T p) (B p))
              (shadow_lift2 G X (below p) (T p)) (shadow_lift2 K X (below p) (B p))
              (repeat_joint2 G B X (below p) (T p) (B p))
              (repeat_joint_equiv2 (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr2 C src order w pri X X (below p) U (face u) pos s.1 t.1 z)
              (rc2 src order w pri (below p) pos v)))).
    pose (fields := fun z : rel2 src order w pri U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 2%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
End Pair.
