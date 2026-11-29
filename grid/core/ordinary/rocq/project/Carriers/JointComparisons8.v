From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.CochainMatching Carriers.CollageBase Carriers.Collage15 Carriers.JointComparisons3.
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
  Definition joint4 (U:Reg) (V W:Amb) (s:collage4 G X U V) (t:collage4 K X U W) : Type0 :=
    { z:(joint3 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((joint3 G B X) (below p) (T p) (B p)) f.2 g.2
        (joint_res3 G B X (face u) a b s.1 t.1 z) = joint_const3 G B X (below p) (T p) (B p) v}}.
  Definition joint_res4 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage4 G X U' V') (t:collage4 K X U' W')
    (z:joint4 U' V' W' s t) :
    joint4 U V W (collage_res4 G X i j s) (collage_res4 K X i k t) :=
    (joint_res3 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const4 U V W {x y:X} (v:x=y) :
    joint4 U V W (collage_const4 G X U V x) (collage_const4 K X U W y) :=
    (joint_const3 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const3 G B X (below p) (T p) (B p) v = joint_const3 G B X (below p) (T p) (B p) w) v idpath).

  Definition parallel4 (U:Reg) (V W:Amb) (s:shadow4 G X U V) (t:shadow4 K X U W) : Type0 :=
    { z:(parallel3 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((parallel3 G B X) (below p) (T p) (B p)) f.2 g.2
        (parallel_res3 G B X (face u) a b s.1 t.1 z) = parallel_const3 G B X (below p) (T p) (B p) v}}.
  Definition parallel_res4 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow4 G X U' V') (t:shadow4 K X U' W')
    (z:parallel4 U' V' W' s t) :
    parallel4 U V W (shadow_res4 G X i j s) (shadow_res4 K X i k t) :=
    (parallel_res3 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const4 U V W {x y:X} (v:x=y) :
    parallel4 U V W (shadow_const4 G X U V x) (shadow_const4 K X U W y) :=
    (parallel_const3 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const3 G B X (below p) (T p) (B p) v = parallel_const3 G B X (below p) (T p) (B p) w) v idpath).

  Definition joint5 (U:Reg) (V W:Amb) (s:collage5 G X U V) (t:collage5 K X U W) : Type0 :=
    { z:joint4 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (joint4 (below p) (T p) (B p)) f.2 g.2
        (joint_res4 (face u) a b s.1 t.1 z) = joint_const4 (below p) (T p) (B p) v}}.
  Definition joint_res5 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage5 G X U' V') (t:collage5 K X U' W')
    (z:joint5 U' V' W' s t) :
    joint5 U V W (collage_res5 G X i j s) (collage_res5 K X i k t) :=
    (joint_res4 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const5 U V W {x y:X} (v:x=y) :
    joint5 U V W (collage_const5 G X U V x) (collage_const5 K X U W y) :=
    (joint_const4 U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const4 (below p) (T p) (B p) v = joint_const4 (below p) (T p) (B p) w) v idpath).

  Definition parallel5 (U:Reg) (V W:Amb) (s:shadow5 G X U V) (t:shadow5 K X U W) : Type0 :=
    { z:parallel4 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (parallel4 (below p) (T p) (B p)) f.2 g.2
        (parallel_res4 (face u) a b s.1 t.1 z) = parallel_const4 (below p) (T p) (B p) v}}.
  Definition parallel_res5 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow5 G X U' V') (t:shadow5 K X U' W')
    (z:parallel5 U' V' W' s t) :
    parallel5 U V W (shadow_res5 G X i j s) (shadow_res5 K X i k t) :=
    (parallel_res4 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const5 U V W {x y:X} (v:x=y) :
    parallel5 U V W (shadow_const5 G X U V x) (shadow_const5 K X U W y) :=
    (parallel_const4 U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const4 (below p) (T p) (B p) v = parallel_const4 (below p) (T p) (B p) w) v idpath).

  Definition joint6 (U:Reg) (V W:Amb) (s:collage6 G X U V) (t:collage6 K X U W) : Type0 :=
    { z:joint5 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (joint5 (below p) (T p) (B p)) f.2 g.2
        (joint_res5 (face u) a b s.1 t.1 z) = joint_const5 (below p) (T p) (B p) v}}.
  Definition joint_res6 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage6 G X U' V') (t:collage6 K X U' W')
    (z:joint6 U' V' W' s t) :
    joint6 U V W (collage_res6 G X i j s) (collage_res6 K X i k t) :=
    (joint_res5 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const6 U V W {x y:X} (v:x=y) :
    joint6 U V W (collage_const6 G X U V x) (collage_const6 K X U W y) :=
    (joint_const5 U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const5 (below p) (T p) (B p) v = joint_const5 (below p) (T p) (B p) w) v idpath).

  Definition parallel6 (U:Reg) (V W:Amb) (s:shadow6 G X U V) (t:shadow6 K X U W) : Type0 :=
    { z:parallel5 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (parallel5 (below p) (T p) (B p)) f.2 g.2
        (parallel_res5 (face u) a b s.1 t.1 z) = parallel_const5 (below p) (T p) (B p) v}}.
  Definition parallel_res6 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow6 G X U' V') (t:shadow6 K X U' W')
    (z:parallel6 U' V' W' s t) :
    parallel6 U V W (shadow_res6 G X i j s) (shadow_res6 K X i k t) :=
    (parallel_res5 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const6 U V W {x y:X} (v:x=y) :
    parallel6 U V W (shadow_const6 G X U V x) (shadow_const6 K X U W y) :=
    (parallel_const5 U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const5 (below p) (T p) (B p) v = parallel_const5 (below p) (T p) (B p) w) v idpath).

  Definition joint7 (U:Reg) (V W:Amb) (s:collage7 G X U V) (t:collage7 K X U W) : Type0 :=
    { z:joint6 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (joint6 (below p) (T p) (B p)) f.2 g.2
        (joint_res6 (face u) a b s.1 t.1 z) = joint_const6 (below p) (T p) (B p) v}}.
  Definition joint_res7 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage7 G X U' V') (t:collage7 K X U' W')
    (z:joint7 U' V' W' s t) :
    joint7 U V W (collage_res7 G X i j s) (collage_res7 K X i k t) :=
    (joint_res6 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const7 U V W {x y:X} (v:x=y) :
    joint7 U V W (collage_const7 G X U V x) (collage_const7 K X U W y) :=
    (joint_const6 U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const6 (below p) (T p) (B p) v = joint_const6 (below p) (T p) (B p) w) v idpath).

  Definition parallel7 (U:Reg) (V W:Amb) (s:shadow7 G X U V) (t:shadow7 K X U W) : Type0 :=
    { z:parallel6 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (parallel6 (below p) (T p) (B p)) f.2 g.2
        (parallel_res6 (face u) a b s.1 t.1 z) = parallel_const6 (below p) (T p) (B p) v}}.
  Definition parallel_res7 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow7 G X U' V') (t:shadow7 K X U' W')
    (z:parallel7 U' V' W' s t) :
    parallel7 U V W (shadow_res7 G X i j s) (shadow_res7 K X i k t) :=
    (parallel_res6 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const7 U V W {x y:X} (v:x=y) :
    parallel7 U V W (shadow_const7 G X U V x) (shadow_const7 K X U W y) :=
    (parallel_const6 U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const6 (below p) (T p) (B p) v = parallel_const6 (below p) (T p) (B p) w) v idpath).

  Definition joint8 (U:Reg) (V W:Amb) (s:collage8 G X U V) (t:collage8 K X U W) : Type0 :=
    { z:joint7 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (joint7 (below p) (T p) (B p)) f.2 g.2
        (joint_res7 (face u) a b s.1 t.1 z) = joint_const7 (below p) (T p) (B p) v}}.
  Definition joint_res8 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage8 G X U' V') (t:collage8 K X U' W')
    (z:joint8 U' V' W' s t) :
    joint8 U V W (collage_res8 G X i j s) (collage_res8 K X i k t) :=
    (joint_res7 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition joint_const8 U V W {x y:X} (v:x=y) :
    joint8 U V W (collage_const8 G X U V x) (collage_const8 K X U W y) :=
    (joint_const7 U V W v;fun p r u a b => @exist (x=y)
      (fun w => joint_const7 (below p) (T p) (B p) v = joint_const7 (below p) (T p) (B p) w) v idpath).

  Definition parallel8 (U:Reg) (V W:Amb) (s:shadow8 G X U V) (t:shadow8 K X U W) : Type0 :=
    { z:parallel7 U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two (parallel7 (below p) (T p) (B p)) f.2 g.2
        (parallel_res7 (face u) a b s.1 t.1 z) = parallel_const7 (below p) (T p) (B p) v}}.
  Definition parallel_res8 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:shadow8 G X U' V') (t:shadow8 K X U' W')
    (z:parallel8 U' V' W' s t) :
    parallel8 U V W (shadow_res8 G X i j s) (shadow_res8 K X i k t) :=
    (parallel_res7 i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition parallel_const8 U V W {x y:X} (v:x=y) :
    parallel8 U V W (shadow_const8 G X U V x) (shadow_const8 K X U W y) :=
    (parallel_const7 U V W v;fun p r u a b => @exist (x=y)
      (fun w => parallel_const7 (below p) (T p) (B p) v = parallel_const7 (below p) (T p) (B p) w) v idpath).
End Pair.
