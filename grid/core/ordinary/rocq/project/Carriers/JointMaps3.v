From SyntheticHopf Require Import Carriers.JointComparisons3 Carriers.Collage3 Carriers.CollageBase Cochains.SourceComparison3.
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.CochainMatching Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Definition match_transport {A B A' B' : Type}
  (R:A->B->Type) (S:A'->B'->Type) (f:A->A') (g:B->B')
  (m:forall a b,R a b -> S (f a) (g b)) {a c b d}
  (h:a=c) (k:b=d) (v:R a b) (w:R c d) (z:transport_two R h k v = w) :
  transport_two S (ap f h) (ap g k) (m a b v) = m c d w.
Proof. destruct h,k. exact (ap (m _ _) z). Defined.
Definition match_transport_equiv {A B A' B' : Type}
  (R:A->B->Type) (S:A'->B'->Type) (f:A->A') (g:B->B')
  (m:forall a b,R a b -> S (f a) (g b)) (good:forall a b, IsEquiv (m a b))
  {a c b d} (h:a=c) (k:b=d) (v:R a b) (w:R c d) :
  IsEquiv (match_transport R S f g m h k v w).
Proof. destruct h,k. exact (equiv_isequiv (equiv_ap (Build_Equiv _ _ _ (good _ _)) v w)). Defined.
Section Pair.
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
  Definition forget_joint0 U V W s t (z:joint0 G B X U V W s t) :
    parallel0 G B X U V W (collage_shadow0 G X U V s) (collage_shadow0 K X U W t) := tt.
  Definition repeat_joint0 U V W (s t:@cochain0 C U X) (z:@rel0 C X X U (@paths@{Set} X) s t) :
    parallel0 G B X U V W (shadow_lift0 G X U V s) (shadow_lift0 K X U W t) := tt.
  Definition forget_joint1 U V W s t (z:joint1 G B X U V W s t) :
    parallel1 G B X U V W (collage_shadow1 G X U V s) (collage_shadow1 K X U W t) :=
    (forget_joint0 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint0 G B X (below p) (T p) (B p))
        (parallel0 G B X (below p) (T p) (B p))
        (collage_shadow0 G X (below p) (T p)) (collage_shadow0 K X (below p) (B p))
        (forget_joint0 (below p) (T p) (B p)) f.2 g.2
        (joint_res0 G B X (face u) a b s.1 t.1 z.1)
        (joint_const0 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint1 U V W (s t:cochain1 src order (coll_weak G) (coll_rank G) U X)
    (z:rel1 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel1 G B X U V W (shadow_lift1 G X U V s) (shadow_lift1 K X U W t) :=
    (repeat_joint0 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (@rel0 C X X (below p) (@paths@{Set} X))
        (parallel0 G B X (below p) (T p) (B p))
        (shadow_lift0 G X (below p) (T p)) (shadow_lift0 K X (below p) (B p))
        (repeat_joint0 (below p) (T p) (B p)) f.2 g.2
        (@rr0 C X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (@rc0 C X X (below p) (@paths@{Set} X) _ _ h.1) h.2)).
  Definition forget_joint2 U V W s t (z:joint2 G B X U V W s t) :
    parallel2 G B X U V W (collage_shadow2 G X U V s) (collage_shadow2 K X U W t) :=
    (forget_joint1 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint1 G B X (below p) (T p) (B p))
        (parallel1 G B X (below p) (T p) (B p))
        (collage_shadow1 G X (below p) (T p)) (collage_shadow1 K X (below p) (B p))
        (forget_joint1 (below p) (T p) (B p)) f.2 g.2
        (joint_res1 G B X (face u) a b s.1 t.1 z.1)
        (joint_const1 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint2 U V W (s t:cochain2 src order (coll_weak G) (coll_rank G) U X)
    (z:rel2 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel2 G B X U V W (shadow_lift2 G X U V s) (shadow_lift2 K X U W t) :=
    (repeat_joint1 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (rel1 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X))
        (parallel1 G B X (below p) (T p) (B p))
        (shadow_lift1 G X (below p) (T p)) (shadow_lift1 K X (below p) (B p))
        (repeat_joint1 (below p) (T p) (B p)) f.2 g.2
        (@rr1 C src order (coll_weak G) (coll_rank G) X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (rc1 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X) h.1) h.2)).
  Definition forget_joint3 U V W s t (z:joint3 G B X U V W s t) :
    parallel3 G B X U V W (collage_shadow3 G X U V s) (collage_shadow3 K X U W t) :=
    (forget_joint2 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint2 G B X (below p) (T p) (B p))
        (parallel2 G B X (below p) (T p) (B p))
        (collage_shadow2 G X (below p) (T p)) (collage_shadow2 K X (below p) (B p))
        (forget_joint2 (below p) (T p) (B p)) f.2 g.2
        (joint_res2 G B X (face u) a b s.1 t.1 z.1)
        (joint_const2 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint3 U V W (s t:cochain3 src order (coll_weak G) (coll_rank G) U X)
    (z:rel3 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel3 G B X U V W (shadow_lift3 G X U V s) (shadow_lift3 K X U W t) :=
    (repeat_joint2 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (rel2 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X))
        (parallel2 G B X (below p) (T p) (B p))
        (shadow_lift2 G X (below p) (T p)) (shadow_lift2 K X (below p) (B p))
        (repeat_joint2 (below p) (T p) (B p)) f.2 g.2
        (@rr2 C src order (coll_weak G) (coll_rank G) X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (rc2 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X) h.1) h.2)).
End Pair.
