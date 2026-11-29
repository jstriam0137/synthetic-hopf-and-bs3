(** Full-history carrier comparison through source dimension nine.
    This extends the existing rank-eight joint comparison by two stages.
    Every intermediate section and every boundary matching path is retained.
    The local geometric hypotheses are exactly those of joint_carried8. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import
  Carriers.JointComparisons8 Carriers.JointComparisons3
  Carriers.JointMaps8 Carriers.JointMaps3 Carriers.JointInversion8
  Carriers.JointSource8 Carriers.JointSource3
  Carriers.JointEvaluation8 Carriers.Collage15 Carriers.CollageBase
  Carriers.CarrierRestrictionData2 Carriers.CollageInversion3
  Cochains.SourceComparison12 Cochains.SourceComparison8
  Cochains.SourceCells Cochains.RelationPaths Cochains.CochainMatching
  Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.

Section Relations9.
  Context {C D : Type0} (G : CollageGeometry C D) (B : C -> DecidableRegion (coll_tl G)) (X : Type0).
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
  Definition joint9 (U:Reg) (V W:Amb) (s:collage9 G X U V) (t:collage9 K X U W) : Type0 :=
    { z:(joint8 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((joint8 G B X) (below p) (T p) (B p)) f.2 g.2
        (joint_res8 G B X (face u) a b s.1 t.1 z) = joint_const8 G B X (below p) (T p) (B p) v}}.
  Definition joint_res9 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage9 G X U' V') (t:collage9 K X U' W')
    (z:joint9 U' V' W' s t) :
    joint9 U V W (collage_res9 G X i j s) (collage_res9 K X i k t) :=
    (joint_res8 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const9 U V W {x y:X} (v:x=y) :
    joint9 U V W (collage_const9 G X U V x) (collage_const9 K X U W y) :=
    (joint_const8 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const8 G B X (below p) (T p) (B p) v = joint_const8 G B X (below p) (T p) (B p) w) v idpath).

  Definition parallel9 (U:Reg) (V W:Amb) (s:shadow9 G X U V) (t:shadow9 K X U W) : Type0 :=
    { z:(parallel8 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((parallel8 G B X) (below p) (T p) (B p)) f.2 g.2
        (parallel_res8 G B X (face u) a b s.1 t.1 z) = parallel_const8 G B X (below p) (T p) (B p) v}}.
  Definition parallel_res9 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow9 G X U' V') (t:shadow9 K X U' W')
    (z:parallel9 U' V' W' s t) :
    parallel9 U V W (shadow_res9 G X i j s) (shadow_res9 K X i k t) :=
    (parallel_res8 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const9 U V W {x y:X} (v:x=y) :
    parallel9 U V W (shadow_const9 G X U V x) (shadow_const9 K X U W y) :=
    (parallel_const8 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const8 G B X (below p) (T p) (B p) v = parallel_const8 G B X (below p) (T p) (B p) w) v idpath).

End Relations9.

Section Relations10.
  Context {C D : Type0} (G : CollageGeometry C D) (B : C -> DecidableRegion (coll_tl G)) (X : Type0).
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
  Definition joint10 (U:Reg) (V W:Amb) (s:collage10 G X U V) (t:collage10 K X U W) : Type0 :=
    { z:(joint9 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((joint9 G B X) (below p) (T p) (B p)) f.2 g.2
        (joint_res9 G B X (face u) a b s.1 t.1 z) = joint_const9 G B X (below p) (T p) (B p) v}}.
  Definition joint_res10 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage10 G X U' V') (t:collage10 K X U' W')
    (z:joint10 U' V' W' s t) :
    joint10 U V W (collage_res10 G X i j s) (collage_res10 K X i k t) :=
    (joint_res9 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const10 U V W {x y:X} (v:x=y) :
    joint10 U V W (collage_const10 G X U V x) (collage_const10 K X U W y) :=
    (joint_const9 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const9 G B X (below p) (T p) (B p) v = joint_const9 G B X (below p) (T p) (B p) w) v idpath).

  Definition parallel10 (U:Reg) (V W:Amb) (s:shadow10 G X U V) (t:shadow10 K X U W) : Type0 :=
    { z:(parallel9 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((parallel9 G B X) (below p) (T p) (B p)) f.2 g.2
        (parallel_res9 G B X (face u) a b s.1 t.1 z) = parallel_const9 G B X (below p) (T p) (B p) v}}.
  Definition parallel_res10 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow10 G X U' V') (t:shadow10 K X U' W')
    (z:parallel10 U' V' W' s t) :
    parallel10 U V W (shadow_res10 G X i j s) (shadow_res10 K X i k t) :=
    (parallel_res9 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const10 U V W {x y:X} (v:x=y) :
    parallel10 U V W (shadow_const10 G X U V x) (shadow_const10 K X U W y) :=
    (parallel_const9 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const9 G B X (below p) (T p) (B p) v = parallel_const9 G B X (below p) (T p) (B p) w) v idpath).

End Relations10.

Section Maps9.
  Context {C D : Type0} (G : CollageGeometry C D) (B : C -> DecidableRegion (coll_tl G)) (X : Type0).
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
  Definition forget_joint9 U V W s t (z:joint9 G B X U V W s t) :
    parallel9 G B X U V W (collage_shadow9 G X U V s) (collage_shadow9 K X U W t) :=
    (forget_joint8 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint8 G B X (below p) (T p) (B p))
        (parallel8 G B X (below p) (T p) (B p))
        (collage_shadow8 G X (below p) (T p)) (collage_shadow8 K X (below p) (B p))
        (forget_joint8 G B X (below p) (T p) (B p)) f.2 g.2
        (joint_res8 G B X (face u) a b s.1 t.1 z.1)
        (joint_const8 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint9 U V W (s t:cochain9 src order (coll_weak G) (coll_rank G) U X)
    (z:rel9 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel9 G B X U V W (shadow_lift9 G X U V s) (shadow_lift9 K X U W t) :=
    (repeat_joint8 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (rel8 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X))
        (parallel8 G B X (below p) (T p) (B p))
        (shadow_lift8 G X (below p) (T p)) (shadow_lift8 K X (below p) (B p))
        (repeat_joint8 G B X (below p) (T p) (B p)) f.2 g.2
        (@rr8 C src order (coll_weak G) (coll_rank G) X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (rc8 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X) h.1) h.2)).
End Maps9.

Section Maps10.
  Context {C D : Type0} (G : CollageGeometry C D) (B : C -> DecidableRegion (coll_tl G)) (X : Type0).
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
  Definition forget_joint10 U V W s t (z:joint10 G B X U V W s t) :
    parallel10 G B X U V W (collage_shadow10 G X U V s) (collage_shadow10 K X U W t) :=
    (forget_joint9 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint9 G B X (below p) (T p) (B p))
        (parallel9 G B X (below p) (T p) (B p))
        (collage_shadow9 G X (below p) (T p)) (collage_shadow9 K X (below p) (B p))
        (forget_joint9 G B X (below p) (T p) (B p)) f.2 g.2
        (joint_res9 G B X (face u) a b s.1 t.1 z.1)
        (joint_const9 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint10 U V W (s t:cochain10 src order (coll_weak G) (coll_rank G) U X)
    (z:rel10 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel10 G B X U V W (shadow_lift10 G X U V s) (shadow_lift10 K X U W t) :=
    (repeat_joint9 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (rel9 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X))
        (parallel9 G B X (below p) (T p) (B p))
        (shadow_lift9 G X (below p) (T p)) (shadow_lift9 K X (below p) (B p))
        (repeat_joint9 G B X (below p) (T p) (B p)) f.2 g.2
        (@rr9 C src order (coll_weak G) (coll_rank G) X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (rc9 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X) h.1) h.2)).
End Maps10.

Section Inversion9.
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
  Definition joint_base9 U V W s t (z:joint9 G B X U V W s t) :=
    joint_base8 G B X U V W s.1 t.1 z.1.
  Definition joint_base_equiv9 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base9 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base8 G B X U V W s.1 t.1)
      (joint_base_equiv8 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const8 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base8 G B X (below p) (T p) (B p)
      (collage_const8 G X (below p) (T p) x) (collage_const8 K X (below p) (B p) y))
      (@joint_const8 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv8 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End Inversion9.

Section Inversion10.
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
  Definition joint_base10 U V W s t (z:joint10 G B X U V W s t) :=
    joint_base9 G B X U V W s.1 t.1 z.1.
  Definition joint_base_equiv10 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (joint_base10 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (joint_base9 G B X U V W s.1 t.1)
      (joint_base_equiv9 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@joint_const9 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (joint_base9 G B X (below p) (T p) (B p)
      (collage_const9 G X (below p) (T p) x) (collage_const9 K X (below p) (B p) y))
      (@joint_const9 _ _ G B X (below p) (T p) (B p) x y)
      (joint_base_equiv9 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End Inversion10.

Section Source9.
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
  Definition repeat_joint_equiv9 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain9 src order w pri U X) : IsEquiv (repeat_joint9 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv8 G B X ident it ib U V W i j s.1 t.1)).
    pose (cell := fun (z : rel8 src order w pri U pos s.1 t.1) (p : C) (r : pri p = 8%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (rel8 src order w pri (below p) pos) (parallel8 G B X (below p) (T p) (B p))
              (shadow_lift8 G X (below p) (T p)) (shadow_lift8 K X (below p) (B p))
              (repeat_joint8 G B X (below p) (T p) (B p))
              (repeat_joint_equiv8 G B X ident it ib (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr8 C src order w pri X X (below p) U (face u) pos s.1 t.1 z)
              (rc8 src order w pri (below p) pos v)))).
    pose (fields := fun z : rel8 src order w pri U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 8%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
End Source9.

Section Source10.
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
  Definition repeat_joint_equiv10 (U:Reg) (V W:Amb)
    (i:CarrierImage tl T U V) (j:CarrierImage tl B U W)
    (s t:cochain10 src order w pri U X) : IsEquiv (repeat_joint10 G B X U V W s t).
  Proof.
    pose (prev := Build_Equiv _ _ _ (repeat_joint_equiv9 G B X ident it ib U V W i j s.1 t.1)).
    pose (cell := fun (z : rel9 src order w pri U pos s.1 t.1) (p : C) (r : pri p = 9%nat) (u : cert U p) =>
      let f := s.2 p r u in let g := t.2 p r u in
          equiv_functor_sigma_id (fun v : f.1 = g.1 =>
            Build_Equiv _ _ _ (match_transport_equiv
              (rel9 src order w pri (below p) pos) (parallel9 G B X (below p) (T p) (B p))
              (shadow_lift9 G X (below p) (T p)) (shadow_lift9 K X (below p) (B p))
              (repeat_joint9 G B X (below p) (T p) (B p))
              (repeat_joint_equiv9 G B X ident it ib (below p) (T p) (B p)
                (inside_image src tl T it p) (inside_image src tl B ib p))
              f.2 g.2 (@rr9 C src order w pri X X (below p) U (face u) pos s.1 t.1 z)
              (rc9 src order w pri (below p) pos v)))).
    pose (fields := fun z : rel9 src order w pri U pos s.1 t.1 =>
      two_image_fields (fun p => pri p = 9%nat) (cert U)
        (fun p => region_inclusion (T p) V) (fun p => region_inclusion (B p) W)
        (fun p r u => match_domain (cell z p r u)) (fun p r u => match_codomain (cell z p r u))
        (fun p u => contr_inhabited_hprop _ (i p (u p (ident p))))
        (fun p u => contr_inhabited_hprop _ (j p (u p (ident p))))
        (cell z)).
    exact (equiv_isequiv (equiv_functor_sigma' prev fields)).
  Qed.
End Source10.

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
  Definition joint_carried10 (s t:cochain10 src order w rk U X) (f:collage10 G X U V) (g:collage10 K X U W)
    (sl:shadow_lift10 G X U V s = collage_shadow10 G X U V f)
    (tl:shadow_lift10 K X U W t = collage_shadow10 K X U W g)
    (seed:joint0 G B X U V W (collage_target10 G X U V f) (collage_target10 K X U W g)) : s=t.
  Proof.
    pose (z := equiv_inverse (Build_Equiv _ _ _ (joint_base_equiv10 G B X ident U V W f g good)) seed).
    pose (h := transport_two (parallel10 G B X U V W) sl^ tl^ (forget_joint10 G B X U V W f g z)).
    pose (r := equiv_inverse (Build_Equiv _ _ _ (repeat_joint_equiv10 G B X ident it ib U V W i j s t)) h).
    exact (decode_relation (rel10 src order w rk U (@paths@{Set} X))
      (functional10 src order w rk (@paths@{Set} X) (fun a => contr_basedpaths a) U)
      (reflexive10 src order w rk U s) r).
  Qed.
End Refinement.

Print Assumptions joint_carried10.
