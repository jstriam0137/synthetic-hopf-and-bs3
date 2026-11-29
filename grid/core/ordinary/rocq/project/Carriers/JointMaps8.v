From SyntheticHopf Require Import Carriers.JointMaps3 Carriers.JointComparisons8 Carriers.JointComparisons3 Carriers.Collage15 Carriers.CollageBase Cochains.SourceComparison3 Cochains.SourceComparison7 Cochains.SourceComparison8.
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.CochainMatching Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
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
  Definition forget_joint4 U V W s t (z:joint4 G B X U V W s t) :
    parallel4 G B X U V W (collage_shadow4 G X U V s) (collage_shadow4 K X U W t) :=
    (forget_joint3 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint3 G B X (below p) (T p) (B p))
        (parallel3 G B X (below p) (T p) (B p))
        (collage_shadow3 G X (below p) (T p)) (collage_shadow3 K X (below p) (B p))
        (forget_joint3 G B X (below p) (T p) (B p)) f.2 g.2
        (joint_res3 G B X (face u) a b s.1 t.1 z.1)
        (joint_const3 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint4 U V W (s t:cochain4 src order (coll_weak G) (coll_rank G) U X)
    (z:rel4 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel4 G B X U V W (shadow_lift4 G X U V s) (shadow_lift4 K X U W t) :=
    (repeat_joint3 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (rel3 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X))
        (parallel3 G B X (below p) (T p) (B p))
        (shadow_lift3 G X (below p) (T p)) (shadow_lift3 K X (below p) (B p))
        (repeat_joint3 G B X (below p) (T p) (B p)) f.2 g.2
        (@rr3 C src order (coll_weak G) (coll_rank G) X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (rc3 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X) h.1) h.2)).
  Definition forget_joint5 U V W s t (z:joint5 G B X U V W s t) :
    parallel5 G B X U V W (collage_shadow5 G X U V s) (collage_shadow5 K X U W t) :=
    (forget_joint4 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint4 G B X (below p) (T p) (B p))
        (parallel4 G B X (below p) (T p) (B p))
        (collage_shadow4 G X (below p) (T p)) (collage_shadow4 K X (below p) (B p))
        (forget_joint4 (below p) (T p) (B p)) f.2 g.2
        (joint_res4 G B X (face u) a b s.1 t.1 z.1)
        (joint_const4 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint5 U V W (s t:cochain5 src order (coll_weak G) (coll_rank G) U X)
    (z:rel5 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel5 G B X U V W (shadow_lift5 G X U V s) (shadow_lift5 K X U W t) :=
    (repeat_joint4 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (rel4 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X))
        (parallel4 G B X (below p) (T p) (B p))
        (shadow_lift4 G X (below p) (T p)) (shadow_lift4 K X (below p) (B p))
        (repeat_joint4 (below p) (T p) (B p)) f.2 g.2
        (@rr4 C src order (coll_weak G) (coll_rank G) X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (rc4 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X) h.1) h.2)).
  Definition forget_joint6 U V W s t (z:joint6 G B X U V W s t) :
    parallel6 G B X U V W (collage_shadow6 G X U V s) (collage_shadow6 K X U W t) :=
    (forget_joint5 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint5 G B X (below p) (T p) (B p))
        (parallel5 G B X (below p) (T p) (B p))
        (collage_shadow5 G X (below p) (T p)) (collage_shadow5 K X (below p) (B p))
        (forget_joint5 (below p) (T p) (B p)) f.2 g.2
        (joint_res5 G B X (face u) a b s.1 t.1 z.1)
        (joint_const5 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint6 U V W (s t:cochain6 src order (coll_weak G) (coll_rank G) U X)
    (z:rel6 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel6 G B X U V W (shadow_lift6 G X U V s) (shadow_lift6 K X U W t) :=
    (repeat_joint5 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (rel5 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X))
        (parallel5 G B X (below p) (T p) (B p))
        (shadow_lift5 G X (below p) (T p)) (shadow_lift5 K X (below p) (B p))
        (repeat_joint5 (below p) (T p) (B p)) f.2 g.2
        (@rr5 C src order (coll_weak G) (coll_rank G) X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (rc5 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X) h.1) h.2)).
  Definition forget_joint7 U V W s t (z:joint7 G B X U V W s t) :
    parallel7 G B X U V W (collage_shadow7 G X U V s) (collage_shadow7 K X U W t) :=
    (forget_joint6 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint6 G B X (below p) (T p) (B p))
        (parallel6 G B X (below p) (T p) (B p))
        (collage_shadow6 G X (below p) (T p)) (collage_shadow6 K X (below p) (B p))
        (forget_joint6 (below p) (T p) (B p)) f.2 g.2
        (joint_res6 G B X (face u) a b s.1 t.1 z.1)
        (joint_const6 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint7 U V W (s t:cochain7 src order (coll_weak G) (coll_rank G) U X)
    (z:rel7 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel7 G B X U V W (shadow_lift7 G X U V s) (shadow_lift7 K X U W t) :=
    (repeat_joint6 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (rel6 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X))
        (parallel6 G B X (below p) (T p) (B p))
        (shadow_lift6 G X (below p) (T p)) (shadow_lift6 K X (below p) (B p))
        (repeat_joint6 (below p) (T p) (B p)) f.2 g.2
        (@rr6 C src order (coll_weak G) (coll_rank G) X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (rc6 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X) h.1) h.2)).
  Definition forget_joint8 U V W s t (z:joint8 G B X U V W s t) :
    parallel8 G B X U V W (collage_shadow8 G X U V s) (collage_shadow8 K X U W t) :=
    (forget_joint7 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (joint7 G B X (below p) (T p) (B p))
        (parallel7 G B X (below p) (T p) (B p))
        (collage_shadow7 G X (below p) (T p)) (collage_shadow7 K X (below p) (B p))
        (forget_joint7 (below p) (T p) (B p)) f.2 g.2
        (joint_res7 G B X (face u) a b s.1 t.1 z.1)
        (joint_const7 G B X (below p) (T p) (B p) h.1) h.2)).
  Definition repeat_joint8 U V W (s t:cochain8 src order (coll_weak G) (coll_rank G) U X)
    (z:rel8 src order (coll_weak G) (coll_rank G) U (@paths@{Set} X) s t) :
    parallel8 G B X U V W (shadow_lift8 G X U V s) (shadow_lift8 K X U W t) :=
    (repeat_joint7 U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u in let g := t.2 p r u in let h := z.2 p r u in
      (h.1; match_transport (rel7 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X))
        (parallel7 G B X (below p) (T p) (B p))
        (shadow_lift7 G X (below p) (T p)) (shadow_lift7 K X (below p) (B p))
        (repeat_joint7 (below p) (T p) (B p)) f.2 g.2
        (@rr7 C src order (coll_weak G) (coll_rank G) X X (below p) U (face u) (@paths@{Set} X) s.1 t.1 z.1)
        (rc7 src order (coll_weak G) (coll_rank G) (below p) (@paths@{Set} X) h.1) h.2)).
End Pair.
