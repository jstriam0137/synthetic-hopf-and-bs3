From SyntheticHopf Require Import Carriers.JointComparisons8 Carriers.JointComparisons3 Carriers.Collage15 Carriers.CollageBase Carriers.JointSource3 Carriers.JointMaps8 Cochains.SourceComparison8 Cochains.SourceComparison7 Cochains.SourceComparison3 Carriers.JointMaps3 Carriers.CarrierRestrictionData2 Cochains.SourceCells.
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
  Context (ident:forall p, order p p)
    (it:forall q p,src q p -> region_inclusion (T q) (T p))
    (ib:forall q p,src q p -> region_inclusion (B q) (B p)).
  Local Notation pri := (coll_rank G).
  Local Notation w := (coll_weak G).
  Local Notation pos := (@paths@{Set} X).
  Definition repeat_joint_equiv4 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain4 src order w pri U X) : IsEquiv (repeat_joint4 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv3 G B X ident it ib U V W i j s.1 t.1)).
    pose (cell := fun (z : rel3 src order w pri U pos s.1 t.1) (p : C) (r : pri p = 3%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (rel3 src order w pri (below p) pos) (parallel3 G B X (below p) (T p) (B p))
              (shadow_lift3 G X (below p) (T p)) (shadow_lift3 K X (below p) (B p))
              (repeat_joint3 G B X (below p) (T p) (B p))
              (repeat_joint_equiv3 G B X ident it ib (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr3 C src order w pri X X (below p) U (face u) pos s.1 t.1 z)
              (rc3 src order w pri (below p) pos v)))).
    pose (fields := fun z : rel3 src order w pri U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 3%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
  Definition repeat_joint_equiv5 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain5 src order w pri U X) : IsEquiv (repeat_joint5 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv4 U V W i j s.1 t.1)).
    pose (cell := fun (z : rel4 src order w pri U pos s.1 t.1) (p : C) (r : pri p = 4%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (rel4 src order w pri (below p) pos) (parallel4 G B X (below p) (T p) (B p))
              (shadow_lift4 G X (below p) (T p)) (shadow_lift4 K X (below p) (B p))
              (repeat_joint4 G B X (below p) (T p) (B p))
              (repeat_joint_equiv4 (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr4 C src order w pri X X (below p) U (face u) pos s.1 t.1 z)
              (rc4 src order w pri (below p) pos v)))).
    pose (fields := fun z : rel4 src order w pri U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 4%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
  Definition repeat_joint_equiv6 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain6 src order w pri U X) : IsEquiv (repeat_joint6 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv5 U V W i j s.1 t.1)).
    pose (cell := fun (z : rel5 src order w pri U pos s.1 t.1) (p : C) (r : pri p = 5%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (rel5 src order w pri (below p) pos) (parallel5 G B X (below p) (T p) (B p))
              (shadow_lift5 G X (below p) (T p)) (shadow_lift5 K X (below p) (B p))
              (repeat_joint5 G B X (below p) (T p) (B p))
              (repeat_joint_equiv5 (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr5 C src order w pri X X (below p) U (face u) pos s.1 t.1 z)
              (rc5 src order w pri (below p) pos v)))).
    pose (fields := fun z : rel5 src order w pri U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 5%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
  Definition repeat_joint_equiv7 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain7 src order w pri U X) : IsEquiv (repeat_joint7 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv6 U V W i j s.1 t.1)).
    pose (cell := fun (z : rel6 src order w pri U pos s.1 t.1) (p : C) (r : pri p = 6%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (rel6 src order w pri (below p) pos) (parallel6 G B X (below p) (T p) (B p))
              (shadow_lift6 G X (below p) (T p)) (shadow_lift6 K X (below p) (B p))
              (repeat_joint6 G B X (below p) (T p) (B p))
              (repeat_joint_equiv6 (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr6 C src order w pri X X (below p) U (face u) pos s.1 t.1 z)
              (rc6 src order w pri (below p) pos v)))).
    pose (fields := fun z : rel6 src order w pri U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 6%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
  Definition repeat_joint_equiv8 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain8 src order w pri U X) : IsEquiv (repeat_joint8 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv7 U V W i j s.1 t.1)).
    pose (cell := fun (z : rel7 src order w pri U pos s.1 t.1) (p : C) (r : pri p = 7%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (rel7 src order w pri (below p) pos) (parallel7 G B X (below p) (T p) (B p))
              (shadow_lift7 G X (below p) (T p)) (shadow_lift7 K X (below p) (B p))
              (repeat_joint7 G B X (below p) (T p) (B p))
              (repeat_joint_equiv7 (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr7 C src order w pri X X (below p) U (face u) pos s.1 t.1 z)
              (rc7 src order w pri (below p) pos v)))).
    pose (fields := fun z : rel7 src order w pri U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 7%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
End Pair.
