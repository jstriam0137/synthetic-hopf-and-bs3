From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.CochainMatching Carriers.CollageBase Carriers.Collage15.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Definition coll_rebox {C D : Type0} (G : CollageGeometry C D)
  (B : C -> DecidableRegion (coll_tl G)) : CollageGeometry C D :=
  Build_CollageGeometry C D (coll_pr G) (coll_le G) (coll_weak G) (coll_rank G)
    (coll_tf G) (coll_tl G) (coll_tw G) (coll_dim G) B.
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
  Definition joint0 (U:Reg) (V W:Amb) (s:collage0 G X U V) (t:collage0 K X U W) : Type0 :=
    rel10 tr tl tw dim (both V W) (@paths@{Set} X)
      (res10 tr tl tw dim (left V W) s.1.1.1.1.1.1.1)
      (res10 tr tl tw dim (right V W) t.1.1.1.1.1.1.1).
  Definition joint_res0 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage0 G X U' V') (t:collage0 K X U' W')
    (z:joint0 U' V' W' s t) :
    joint0 U V W (collage_res0 G X i j s) (collage_res0 K X i k t) :=
    @rr10 D tr tl tw dim X X (both V W) (both V' W')
      (fun p v => (j p (fst v), k p (snd v))) (@paths@{Set} X)
      (res10 tr tl tw dim (left V' W') s.1.1.1.1.1.1.1)
      (res10 tr tl tw dim (right V' W') t.1.1.1.1.1.1.1) z.
  Definition joint_const0 U V W {x y:X} (v:x=y) :
    joint0 U V W (collage_const0 G X U V x) (collage_const0 K X U W y) :=
    rc10 tr tl tw dim (both V W) (@paths@{Set} X) v.
  Definition parallel0 (U:Reg) (V W:Amb) (s:shadow0 G X U V) (t:shadow0 K X U W) : Type0 := Unit.
  Definition parallel_res0 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow0 G X U' V') (t:shadow0 K X U' W')
    (z:parallel0 U' V' W' s t) :
    parallel0 U V W (shadow_res0 G X i j s) (shadow_res0 K X i k t) := tt.
  Definition parallel_const0 U V W {x y:X} (v:x=y) :
    parallel0 U V W (shadow_const0 G X U V x) (shadow_const0 K X U W y) := tt.
  Definition joint1 (U:Reg) (V W:Amb) (s:collage1 G X U V) (t:collage1 K X U W) : Type0 :=
    { z:joint0 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (joint0 (below p) (T p) (B p)) f.2 g.2
        (joint_res0 (face u) a b s.1 t.1 z) = joint_const0 (below p) (T p) (B p) v}}.
  Definition joint_res1 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage1 G X U' V') (t:collage1 K X U' W')
    (z:joint1 U' V' W' s t) :
    joint1 U V W (collage_res1 G X i j s) (collage_res1 K X i k t) :=
    (joint_res0 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const1 U V W {x y:X} (v:x=y) :
    joint1 U V W (collage_const1 G X U V x) (collage_const1 K X U W y) :=
    (joint_const0 U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const0 (below p) (T p) (B p) v = joint_const0 (below p) (T p) (B p) w) v idpath).

  Definition parallel1 (U:Reg) (V W:Amb) (s:shadow1 G X U V) (t:shadow1 K X U W) : Type0 :=
    { z:parallel0 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (parallel0 (below p) (T p) (B p)) f.2 g.2
        (parallel_res0 (face u) a b s.1 t.1 z) = parallel_const0 (below p) (T p) (B p) v}}.
  Definition parallel_res1 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow1 G X U' V') (t:shadow1 K X U' W')
    (z:parallel1 U' V' W' s t) :
    parallel1 U V W (shadow_res1 G X i j s) (shadow_res1 K X i k t) :=
    (parallel_res0 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const1 U V W {x y:X} (v:x=y) :
    parallel1 U V W (shadow_const1 G X U V x) (shadow_const1 K X U W y) :=
    (parallel_const0 U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const0 (below p) (T p) (B p) v = parallel_const0 (below p) (T p) (B p) w) v idpath).
  Definition joint2 (U:Reg) (V W:Amb) (s:collage2 G X U V) (t:collage2 K X U W) : Type0 :=
    { z:joint1 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (joint1 (below p) (T p) (B p)) f.2 g.2
        (joint_res1 (face u) a b s.1 t.1 z) = joint_const1 (below p) (T p) (B p) v}}.
  Definition joint_res2 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage2 G X U' V') (t:collage2 K X U' W')
    (z:joint2 U' V' W' s t) :
    joint2 U V W (collage_res2 G X i j s) (collage_res2 K X i k t) :=
    (joint_res1 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const2 U V W {x y:X} (v:x=y) :
    joint2 U V W (collage_const2 G X U V x) (collage_const2 K X U W y) :=
    (joint_const1 U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const1 (below p) (T p) (B p) v = joint_const1 (below p) (T p) (B p) w) v idpath).

  Definition parallel2 (U:Reg) (V W:Amb) (s:shadow2 G X U V) (t:shadow2 K X U W) : Type0 :=
    { z:parallel1 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (parallel1 (below p) (T p) (B p)) f.2 g.2
        (parallel_res1 (face u) a b s.1 t.1 z) = parallel_const1 (below p) (T p) (B p) v}}.
  Definition parallel_res2 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow2 G X U' V') (t:shadow2 K X U' W')
    (z:parallel2 U' V' W' s t) :
    parallel2 U V W (shadow_res2 G X i j s) (shadow_res2 K X i k t) :=
    (parallel_res1 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const2 U V W {x y:X} (v:x=y) :
    parallel2 U V W (shadow_const2 G X U V x) (shadow_const2 K X U W y) :=
    (parallel_const1 U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const1 (below p) (T p) (B p) v = parallel_const1 (below p) (T p) (B p) w) v idpath).
  Definition joint3 (U:Reg) (V W:Amb) (s:collage3 G X U V) (t:collage3 K X U W) : Type0 :=
    { z:joint2 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (joint2 (below p) (T p) (B p)) f.2 g.2
        (joint_res2 (face u) a b s.1 t.1 z) = joint_const2 (below p) (T p) (B p) v}}.
  Definition joint_res3 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage3 G X U' V') (t:collage3 K X U' W')
    (z:joint3 U' V' W' s t) :
    joint3 U V W (collage_res3 G X i j s) (collage_res3 K X i k t) :=
    (joint_res2 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const3 U V W {x y:X} (v:x=y) :
    joint3 U V W (collage_const3 G X U V x) (collage_const3 K X U W y) :=
    (joint_const2 U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const2 (below p) (T p) (B p) v = joint_const2 (below p) (T p) (B p) w) v idpath).

  Definition parallel3 (U:Reg) (V W:Amb) (s:shadow3 G X U V) (t:shadow3 K X U W) : Type0 :=
    { z:parallel2 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (parallel2 (below p) (T p) (B p)) f.2 g.2
        (parallel_res2 (face u) a b s.1 t.1 z) = parallel_const2 (below p) (T p) (B p) v}}.
  Definition parallel_res3 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow3 G X U' V') (t:shadow3 K X U' W')
    (z:parallel3 U' V' W' s t) :
    parallel3 U V W (shadow_res3 G X i j s) (shadow_res3 K X i k t) :=
    (parallel_res2 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const3 U V W {x y:X} (v:x=y) :
    parallel3 U V W (shadow_const3 G X U V x) (shadow_const3 K X U W y) :=
    (parallel_const2 U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const2 (below p) (T p) (B p) v = parallel_const2 (below p) (T p) (B p) w) v idpath).
End Pair.
