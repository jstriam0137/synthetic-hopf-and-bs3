(** FULL target-height-seventeen carrier matching, with source matching
    through height ten.  The base relation retains all target histories,
    so intrinsically thirteen-dimensional interpolation boxes are covered.
    The source conclusion retains every matching path through dimension nine.
    This is a finite extension of the original contractible-fibre proof.

    Application boundary: this module compares two supplied complete
    collage histories over the same source and target grids.  The actual
    quaternionic associator additionally requires a realization map from
    the two original binary collage rooms to a cylinder endpoint, with
    commuting input/output squares.  That map must account for grid
    subdivision 64 -> 1024 and compressed/padded coordinates; the other
    endpoint must be compared with the direct ternary reader.  Those
    chart/composition comparisons are not premises silently discharged
    by the present local matching argument.  Also, constructing the
    source-to-parameter reader needs a source-local variant of collage
    inversion: the parameter-box rank bound is proved on the actual
    triple boundary, while the existing collage_value constructor asks
    for solidity at every source cell.  The good hypothesis below is
    already source-local; it does not supply that separate inversion.
    The comparison also consumes its stated full target relation seed;
    an automatic diagonal seed from equality of arbitrary target sections
    is a separate finite relation-reflexivity construction. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import
  Carriers.JointComparisons3 Carriers.JointComparisons8
  Carriers.JointMaps3 Carriers.JointMaps8 Carriers.JointSource3 Carriers.JointSource8
  Carriers.Collage15 Carriers.CollageBase Carriers.CollageInversion3
  Carriers.CarrierRestrictionData2 Cochains.SourceComparison12
  Cochains.SourceComparison3 Cochains.SourceComparison7 Cochains.SourceComparison8
  Cochains.CochainMatching Cochains.GradedSections Cochains.SourceCells
  Cochains.RelationPaths Cochains.SectionExpansion Cochains.SectionRestriction Cochains.Regions
  Cochains.RestrictionCoherence
  Carriers.OctonionCarrierCore.
Require Import QuaternionicProjectiveStage2.AssociatorComparisonTarget17
  QuaternionicProjectiveStage2.AssociatorComparisonJoint10.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.

Section FullBase.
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
  Definition full_joint0 (U:Reg) (V W:Amb) (s:collage0 G X U V) (t:collage0 K X U W) : Type0 :=
    comparison_rel17 tr tl tw dim (both V W) (@paths@{Set} X)
      (res17 tr tl tw dim (left V W) s)
      (res17 tr tl tw dim (right V W) t).
  Definition full_joint_res0 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage0 G X U' V') (t:collage0 K X U' W')
    (z:full_joint0 U' V' W' s t) :
    full_joint0 U V W (collage_res0 G X i j s) (collage_res0 K X i k t) :=
    @comparison_rr17 D tr tl tw dim X X (both V W) (both V' W')
      (fun p v => (j p (fst v), k p (snd v))) (@paths@{Set} X)
      (res17 tr tl tw dim (left V' W') s)
      (res17 tr tl tw dim (right V' W') t) z.
  Definition full_joint_const0 U V W {x y:X} (v:x=y) :
    full_joint0 U V W (collage_const0 G X U V x) (collage_const0 K X U W y) :=
    comparison_rc17 tr tl tw dim (both V W) (@paths@{Set} X) v.
End FullBase.

Section FullRelations1.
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
  Definition full_joint1 (U:Reg) (V W:Amb) (s:collage1 G X U V) (t:collage1 K X U W) : Type0 :=
    { z:(full_joint0 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint0 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res0 G B X (face u) a b s.1 t.1 z) = full_joint_const0 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res1 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage1 G X U' V') (t:collage1 K X U' W')
    (z:full_joint1 U' V' W' s t) :
    full_joint1 U V W (collage_res1 G X i j s) (collage_res1 K X i k t) :=
    (full_joint_res0 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const1 U V W {x y:X} (v:x=y) :
    full_joint1 U V W (collage_const1 G X U V x) (collage_const1 K X U W y) :=
    (full_joint_const0 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const0 G B X (below p) (T p) (B p) v = full_joint_const0 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations1.

Section FullRelations2.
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
  Definition full_joint2 (U:Reg) (V W:Amb) (s:collage2 G X U V) (t:collage2 K X U W) : Type0 :=
    { z:(full_joint1 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint1 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res1 G B X (face u) a b s.1 t.1 z) = full_joint_const1 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res2 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage2 G X U' V') (t:collage2 K X U' W')
    (z:full_joint2 U' V' W' s t) :
    full_joint2 U V W (collage_res2 G X i j s) (collage_res2 K X i k t) :=
    (full_joint_res1 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const2 U V W {x y:X} (v:x=y) :
    full_joint2 U V W (collage_const2 G X U V x) (collage_const2 K X U W y) :=
    (full_joint_const1 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const1 G B X (below p) (T p) (B p) v = full_joint_const1 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations2.

Section FullRelations3.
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
  Definition full_joint3 (U:Reg) (V W:Amb) (s:collage3 G X U V) (t:collage3 K X U W) : Type0 :=
    { z:(full_joint2 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint2 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res2 G B X (face u) a b s.1 t.1 z) = full_joint_const2 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res3 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage3 G X U' V') (t:collage3 K X U' W')
    (z:full_joint3 U' V' W' s t) :
    full_joint3 U V W (collage_res3 G X i j s) (collage_res3 K X i k t) :=
    (full_joint_res2 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const3 U V W {x y:X} (v:x=y) :
    full_joint3 U V W (collage_const3 G X U V x) (collage_const3 K X U W y) :=
    (full_joint_const2 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const2 G B X (below p) (T p) (B p) v = full_joint_const2 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations3.

Section FullRelations4.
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
  Definition full_joint4 (U:Reg) (V W:Amb) (s:collage4 G X U V) (t:collage4 K X U W) : Type0 :=
    { z:(full_joint3 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint3 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res3 G B X (face u) a b s.1 t.1 z) = full_joint_const3 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res4 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage4 G X U' V') (t:collage4 K X U' W')
    (z:full_joint4 U' V' W' s t) :
    full_joint4 U V W (collage_res4 G X i j s) (collage_res4 K X i k t) :=
    (full_joint_res3 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const4 U V W {x y:X} (v:x=y) :
    full_joint4 U V W (collage_const4 G X U V x) (collage_const4 K X U W y) :=
    (full_joint_const3 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const3 G B X (below p) (T p) (B p) v = full_joint_const3 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations4.

Section FullRelations5.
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
  Definition full_joint5 (U:Reg) (V W:Amb) (s:collage5 G X U V) (t:collage5 K X U W) : Type0 :=
    { z:(full_joint4 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint4 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res4 G B X (face u) a b s.1 t.1 z) = full_joint_const4 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res5 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage5 G X U' V') (t:collage5 K X U' W')
    (z:full_joint5 U' V' W' s t) :
    full_joint5 U V W (collage_res5 G X i j s) (collage_res5 K X i k t) :=
    (full_joint_res4 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const5 U V W {x y:X} (v:x=y) :
    full_joint5 U V W (collage_const5 G X U V x) (collage_const5 K X U W y) :=
    (full_joint_const4 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const4 G B X (below p) (T p) (B p) v = full_joint_const4 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations5.

Section FullRelations6.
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
  Definition full_joint6 (U:Reg) (V W:Amb) (s:collage6 G X U V) (t:collage6 K X U W) : Type0 :=
    { z:(full_joint5 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint5 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res5 G B X (face u) a b s.1 t.1 z) = full_joint_const5 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res6 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage6 G X U' V') (t:collage6 K X U' W')
    (z:full_joint6 U' V' W' s t) :
    full_joint6 U V W (collage_res6 G X i j s) (collage_res6 K X i k t) :=
    (full_joint_res5 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const6 U V W {x y:X} (v:x=y) :
    full_joint6 U V W (collage_const6 G X U V x) (collage_const6 K X U W y) :=
    (full_joint_const5 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const5 G B X (below p) (T p) (B p) v = full_joint_const5 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations6.

Section FullRelations7.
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
  Definition full_joint7 (U:Reg) (V W:Amb) (s:collage7 G X U V) (t:collage7 K X U W) : Type0 :=
    { z:(full_joint6 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint6 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res6 G B X (face u) a b s.1 t.1 z) = full_joint_const6 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res7 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage7 G X U' V') (t:collage7 K X U' W')
    (z:full_joint7 U' V' W' s t) :
    full_joint7 U V W (collage_res7 G X i j s) (collage_res7 K X i k t) :=
    (full_joint_res6 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const7 U V W {x y:X} (v:x=y) :
    full_joint7 U V W (collage_const7 G X U V x) (collage_const7 K X U W y) :=
    (full_joint_const6 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const6 G B X (below p) (T p) (B p) v = full_joint_const6 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations7.

Section FullRelations8.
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
  Definition full_joint8 (U:Reg) (V W:Amb) (s:collage8 G X U V) (t:collage8 K X U W) : Type0 :=
    { z:(full_joint7 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint7 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res7 G B X (face u) a b s.1 t.1 z) = full_joint_const7 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res8 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage8 G X U' V') (t:collage8 K X U' W')
    (z:full_joint8 U' V' W' s t) :
    full_joint8 U V W (collage_res8 G X i j s) (collage_res8 K X i k t) :=
    (full_joint_res7 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const8 U V W {x y:X} (v:x=y) :
    full_joint8 U V W (collage_const8 G X U V x) (collage_const8 K X U W y) :=
    (full_joint_const7 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const7 G B X (below p) (T p) (B p) v = full_joint_const7 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations8.

Section FullRelations9.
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
  Definition full_joint9 (U:Reg) (V W:Amb) (s:collage9 G X U V) (t:collage9 K X U W) : Type0 :=
    { z:(full_joint8 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint8 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res8 G B X (face u) a b s.1 t.1 z) = full_joint_const8 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res9 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage9 G X U' V') (t:collage9 K X U' W')
    (z:full_joint9 U' V' W' s t) :
    full_joint9 U V W (collage_res9 G X i j s) (collage_res9 K X i k t) :=
    (full_joint_res8 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const9 U V W {x y:X} (v:x=y) :
    full_joint9 U V W (collage_const9 G X U V x) (collage_const9 K X U W y) :=
    (full_joint_const8 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const8 G B X (below p) (T p) (B p) v = full_joint_const8 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations9.

Section FullRelations10.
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
  Definition full_joint10 (U:Reg) (V W:Amb) (s:collage10 G X U V) (t:collage10 K X U W) : Type0 :=
    { z:(full_joint9 G B X) U V W s.1 t.1 & forall p r (u:cert U p)
      (a:region_inclusion (T p) V) (b:region_inclusion (B p) W),
      let f := s.2 p r u a in let g := t.2 p r u b in
      {v:f.1 = g.1 & transport_two ((full_joint9 G B X) (below p) (T p) (B p)) f.2 g.2
        (full_joint_res9 G B X (face u) a b s.1 t.1 z) = full_joint_const9 G B X (below p) (T p) (B p) v}}.
  Definition full_joint_res10 {U U':Reg} {V V' W W':Amb} (i:forall p,U p->U' p)
    (j:region_inclusion V V') (k:region_inclusion W W') (s:collage10 G X U' V') (t:collage10 K X U' W')
    (z:full_joint10 U' V' W' s t) :
    full_joint10 U V W (collage_res10 G X i j s) (collage_res10 K X i k t) :=
    (full_joint_res9 G B X i j k s.1 t.1 z.1; fun p r u a b =>
      z.2 p r (map_certificate order i u) (fun d v => j d (a d v)) (fun d v => k d (b d v))).
  Definition full_joint_const10 U V W {x y:X} (v:x=y) :
    full_joint10 U V W (collage_const10 G X U V x) (collage_const10 K X U W y) :=
    (full_joint_const9 G B X U V W v;fun p r u a b => @exist (x=y)
      (fun w => full_joint_const9 G B X (below p) (T p) (B p) v = full_joint_const9 G B X (below p) (T p) (B p) w) v idpath).

End FullRelations10.

Section FullForgetBase.
  Context {C D:Type0} (G:CollageGeometry C D) (B:C->DecidableRegion (coll_tl G)) (X:Type0).
  Definition full_forget_joint0 U V W s t (z:full_joint0 G B X U V W s t)
    : parallel0 G B X U V W (collage_shadow0 G X U V s)
      (collage_shadow0 (coll_rebox G B) X U W t) := tt.
End FullForgetBase.

Section FullForget1.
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
  Definition full_forget_joint1 U V W s t (z:full_joint1 G B X U V W s t) :
    parallel1 G B X U V W (collage_shadow1 G X U V s) (collage_shadow1 K X U W t) :=
    (full_forget_joint0 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint0 G B X (below p) (T p) (B p))
        (parallel0 G B X (below p) (T p) (B p))
        (collage_shadow0 G X (below p) (T p)) (collage_shadow0 K X (below p) (B p))
        (full_forget_joint0 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res0 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const0 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget1.

Section FullForget2.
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
  Definition full_forget_joint2 U V W s t (z:full_joint2 G B X U V W s t) :
    parallel2 G B X U V W (collage_shadow2 G X U V s) (collage_shadow2 K X U W t) :=
    (full_forget_joint1 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint1 G B X (below p) (T p) (B p))
        (parallel1 G B X (below p) (T p) (B p))
        (collage_shadow1 G X (below p) (T p)) (collage_shadow1 K X (below p) (B p))
        (full_forget_joint1 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res1 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const1 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget2.

Section FullForget3.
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
  Definition full_forget_joint3 U V W s t (z:full_joint3 G B X U V W s t) :
    parallel3 G B X U V W (collage_shadow3 G X U V s) (collage_shadow3 K X U W t) :=
    (full_forget_joint2 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint2 G B X (below p) (T p) (B p))
        (parallel2 G B X (below p) (T p) (B p))
        (collage_shadow2 G X (below p) (T p)) (collage_shadow2 K X (below p) (B p))
        (full_forget_joint2 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res2 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const2 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget3.

Section FullForget4.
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
  Definition full_forget_joint4 U V W s t (z:full_joint4 G B X U V W s t) :
    parallel4 G B X U V W (collage_shadow4 G X U V s) (collage_shadow4 K X U W t) :=
    (full_forget_joint3 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint3 G B X (below p) (T p) (B p))
        (parallel3 G B X (below p) (T p) (B p))
        (collage_shadow3 G X (below p) (T p)) (collage_shadow3 K X (below p) (B p))
        (full_forget_joint3 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res3 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const3 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget4.

Section FullForget5.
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
  Definition full_forget_joint5 U V W s t (z:full_joint5 G B X U V W s t) :
    parallel5 G B X U V W (collage_shadow5 G X U V s) (collage_shadow5 K X U W t) :=
    (full_forget_joint4 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint4 G B X (below p) (T p) (B p))
        (parallel4 G B X (below p) (T p) (B p))
        (collage_shadow4 G X (below p) (T p)) (collage_shadow4 K X (below p) (B p))
        (full_forget_joint4 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res4 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const4 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget5.

Section FullForget6.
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
  Definition full_forget_joint6 U V W s t (z:full_joint6 G B X U V W s t) :
    parallel6 G B X U V W (collage_shadow6 G X U V s) (collage_shadow6 K X U W t) :=
    (full_forget_joint5 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint5 G B X (below p) (T p) (B p))
        (parallel5 G B X (below p) (T p) (B p))
        (collage_shadow5 G X (below p) (T p)) (collage_shadow5 K X (below p) (B p))
        (full_forget_joint5 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res5 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const5 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget6.

Section FullForget7.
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
  Definition full_forget_joint7 U V W s t (z:full_joint7 G B X U V W s t) :
    parallel7 G B X U V W (collage_shadow7 G X U V s) (collage_shadow7 K X U W t) :=
    (full_forget_joint6 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint6 G B X (below p) (T p) (B p))
        (parallel6 G B X (below p) (T p) (B p))
        (collage_shadow6 G X (below p) (T p)) (collage_shadow6 K X (below p) (B p))
        (full_forget_joint6 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res6 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const6 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget7.

Section FullForget8.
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
  Definition full_forget_joint8 U V W s t (z:full_joint8 G B X U V W s t) :
    parallel8 G B X U V W (collage_shadow8 G X U V s) (collage_shadow8 K X U W t) :=
    (full_forget_joint7 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint7 G B X (below p) (T p) (B p))
        (parallel7 G B X (below p) (T p) (B p))
        (collage_shadow7 G X (below p) (T p)) (collage_shadow7 K X (below p) (B p))
        (full_forget_joint7 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res7 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const7 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget8.

Section FullForget9.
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
  Definition full_forget_joint9 U V W s t (z:full_joint9 G B X U V W s t) :
    parallel9 G B X U V W (collage_shadow9 G X U V s) (collage_shadow9 K X U W t) :=
    (full_forget_joint8 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint8 G B X (below p) (T p) (B p))
        (parallel8 G B X (below p) (T p) (B p))
        (collage_shadow8 G X (below p) (T p)) (collage_shadow8 K X (below p) (B p))
        (full_forget_joint8 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res8 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const8 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget9.

Section FullForget10.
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
  Definition full_forget_joint10 U V W s t (z:full_joint10 G B X U V W s t) :
    parallel10 G B X U V W (collage_shadow10 G X U V s) (collage_shadow10 K X U W t) :=
    (full_forget_joint9 G B X U V W s.1 t.1 z.1;fun p r u a b =>
      let f := s.2 p r u a in let g := t.2 p r u b in let h := z.2 p r u a b in
      (h.1; match_transport (full_joint9 G B X (below p) (T p) (B p))
        (parallel9 G B X (below p) (T p) (B p))
        (collage_shadow9 G X (below p) (T p)) (collage_shadow9 K X (below p) (B p))
        (full_forget_joint9 G B X (below p) (T p) (B p)) f.2 g.2
        (full_joint_res9 G B X (face u) a b s.1 t.1 z.1)
        (full_joint_const9 G B X (below p) (T p) (B p) h.1) h.2)).
End FullForget10.

Section FullInvertBase.
  Context {C D:Type0} (G:CollageGeometry C D) (B:C->DecidableRegion (coll_tl G)) (X:Type0).
  Definition full_joint_base0 U V W s t (z:full_joint0 G B X U V W s t) := z.
  Definition full_joint_base_equiv0 (identity:forall p,coll_le G p p)
    (U:C->Type0) V W s t
    (good:forall p,U p->forall x y:X,
      IsEquiv (@full_joint_const0 _ _ G B X (proper_region (coll_pr G) p)
        (coll_target G p) (B p) x y))
    : IsEquiv (full_joint_base0 U V W s t) := isequiv_idmap _.
End FullInvertBase.

Section FullInvert1.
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
  Definition full_joint_base1 U V W s t (z:full_joint1 G B X U V W s t) :=
    full_joint_base0 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv1 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base1 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base0 G B X U V W s.1 t.1)
      (full_joint_base_equiv0 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base0 G B X (below p) (T p) (B p)
      (collage_const0 G X (below p) (T p) x) (collage_const0 K X (below p) (B p) y))
      (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv0 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert1.

Section FullInvert2.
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
  Definition full_joint_base2 U V W s t (z:full_joint2 G B X U V W s t) :=
    full_joint_base1 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv2 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base2 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base1 G B X U V W s.1 t.1)
      (full_joint_base_equiv1 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const1 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base1 G B X (below p) (T p) (B p)
      (collage_const1 G X (below p) (T p) x) (collage_const1 K X (below p) (B p) y))
      (@full_joint_const1 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv1 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert2.

Section FullInvert3.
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
  Definition full_joint_base3 U V W s t (z:full_joint3 G B X U V W s t) :=
    full_joint_base2 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv3 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base3 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base2 G B X U V W s.1 t.1)
      (full_joint_base_equiv2 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const2 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base2 G B X (below p) (T p) (B p)
      (collage_const2 G X (below p) (T p) x) (collage_const2 K X (below p) (B p) y))
      (@full_joint_const2 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv2 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert3.

Section FullInvert4.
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
  Definition full_joint_base4 U V W s t (z:full_joint4 G B X U V W s t) :=
    full_joint_base3 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv4 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base4 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base3 G B X U V W s.1 t.1)
      (full_joint_base_equiv3 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const3 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base3 G B X (below p) (T p) (B p)
      (collage_const3 G X (below p) (T p) x) (collage_const3 K X (below p) (B p) y))
      (@full_joint_const3 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv3 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert4.

Section FullInvert5.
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
  Definition full_joint_base5 U V W s t (z:full_joint5 G B X U V W s t) :=
    full_joint_base4 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv5 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base5 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base4 G B X U V W s.1 t.1)
      (full_joint_base_equiv4 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const4 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base4 G B X (below p) (T p) (B p)
      (collage_const4 G X (below p) (T p) x) (collage_const4 K X (below p) (B p) y))
      (@full_joint_const4 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv4 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert5.

Section FullInvert6.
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
  Definition full_joint_base6 U V W s t (z:full_joint6 G B X U V W s t) :=
    full_joint_base5 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv6 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base6 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base5 G B X U V W s.1 t.1)
      (full_joint_base_equiv5 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const5 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base5 G B X (below p) (T p) (B p)
      (collage_const5 G X (below p) (T p) x) (collage_const5 K X (below p) (B p) y))
      (@full_joint_const5 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv5 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert6.

Section FullInvert7.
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
  Definition full_joint_base7 U V W s t (z:full_joint7 G B X U V W s t) :=
    full_joint_base6 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv7 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base7 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base6 G B X U V W s.1 t.1)
      (full_joint_base_equiv6 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const6 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base6 G B X (below p) (T p) (B p)
      (collage_const6 G X (below p) (T p) x) (collage_const6 K X (below p) (B p) y))
      (@full_joint_const6 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv6 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert7.

Section FullInvert8.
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
  Definition full_joint_base8 U V W s t (z:full_joint8 G B X U V W s t) :=
    full_joint_base7 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv8 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base8 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base7 G B X U V W s.1 t.1)
      (full_joint_base_equiv7 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const7 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base7 G B X (below p) (T p) (B p)
      (collage_const7 G X (below p) (T p) x) (collage_const7 K X (below p) (B p) y))
      (@full_joint_const7 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv7 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert8.

Section FullInvert9.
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
  Definition full_joint_base9 U V W s t (z:full_joint9 G B X U V W s t) :=
    full_joint_base8 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv9 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base9 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base8 G B X U V W s.1 t.1)
      (full_joint_base_equiv8 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const8 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base8 G B X (below p) (T p) (B p)
      (collage_const8 G X (below p) (T p) x) (collage_const8 K X (below p) (B p) y))
      (@full_joint_const8 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv8 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert9.

Section FullInvert10.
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
  Definition full_joint_base10 U V W s t (z:full_joint10 G B X U V W s t) :=
    full_joint_base9 G B X U V W s.1 t.1 z.1.
  Definition full_joint_base_equiv10 (U:Reg) V W s t (good:forall p, U p -> forall x y:X,
    IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)) :
    IsEquiv (full_joint_base10 U V W s t).
  Proof.
    refine (@isequiv_compose _ _ _ pr1 _ (full_joint_base9 G B X U V W s.1 t.1)
      (full_joint_base_equiv9 G B X identity U V W s.1 t.1 good)).
    refine (@isequiv_pr1_contr _ _ _). intro z.
    refine (@contr_forall _ _ _ (fun p => @contr_forall _ _ _ (fun r =>
      @contr_forall _ _ _ (fun u => @contr_forall _ _ _ (fun a =>
      @contr_forall _ _ _ (fun b => _)))))).
    set (x := (s.2 p r u a).1). set (y := (t.2 p r u b).1).
    refine (collage_reverse_fibre (@full_joint_const9 _ _ G B X (below p) (T p) (B p) x y) _ _).
    refine (@cancelL_isequiv _ _ _ (full_joint_base9 G B X (below p) (T p) (B p)
      (collage_const9 G X (below p) (T p) x) (collage_const9 K X (below p) (B p) y))
      (@full_joint_const9 _ _ G B X (below p) (T p) (B p) x y)
      (full_joint_base_equiv9 G B X identity (below p) (T p) (B p) _ _ (fun q qf => good q (face u q qf)))
      (good p (u p (identity p)) x y)).
  Qed.
End FullInvert10.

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
    (good:forall p,U p -> forall x y:X, IsEquiv (@full_joint_const0 _ _ G B X (below p) (T p) (B p) x y)).
  Definition full_joint_carried10 (s t:cochain10 src order w rk U X) (f:collage10 G X U V) (g:collage10 K X U W)
    (sl:shadow_lift10 G X U V s = collage_shadow10 G X U V f)
    (tl:shadow_lift10 K X U W t = collage_shadow10 K X U W g)
    (seed:full_joint0 G B X U V W (collage_target10 G X U V f) (collage_target10 K X U W g)) : s=t.
  Proof.
    pose (z := equiv_inverse (Build_Equiv _ _ _ (full_joint_base_equiv10 G B X ident U V W f g good)) seed).
    pose (h := transport_two (parallel10 G B X U V W) sl^ tl^ (full_forget_joint10 G B X U V W f g z)).
    pose (r := equiv_inverse (Build_Equiv _ _ _ (repeat_joint_equiv10 G B X ident it ib U V W i j s t)) h).
    exact (decode_relation (rel10 src order w rk U (@paths@{Set} X))
      (functional10 src order w rk (@paths@{Set} X) (fun a => contr_basedpaths a) U)
      (reflexive10 src order w rk U s) r).
  Qed.
End Refinement.

Section Solid.
  Context `{Funext} {C D : Type0} (G : CollageGeometry C D)
    (B : C -> DecidableRegion (coll_tl G)) (X : Type0) (ident : forall p, coll_tl G p p).
  Local Notation pr := (coll_tf G).
  Local Notation le := (coll_tl G).
  Local Notation weak := (coll_tw G).
  Local Notation rank := (coll_dim G).
  Local Notation T := (coll_target G).
  Context (U : C -> Type0) (V W : DecidableRegion le) (inc : region_inclusion V W).
  Local Notation both := (fun d => (region_member V d * region_member W d)%type).
  Local Notation co := (cochain17 pr le weak rank both X).
  Local Notation cv := (@const17 D pr le weak rank (region_member V) X).
  Local Notation cn := (@const17 D pr le weak rank both X).
  Local Notation R := (comparison_rel17 pr le weak rank both (@paths@{Set} X)).
  Definition full_joint_intersection_unit (solid : IsEquiv cv) : IsEquiv cn.
  Proof.
    pose (proj := fun (d : D) (h : both d) => fst h).
    assert (e : IsEquiv (@res17 D pr le weak rank both (region_member V) proj X)).
    { refine (relative_restriction17 pr le weak rank both (region_member V) proj _ X _).
      - intro p. apply (certificate_decision le both ident).
        + intros q t v h. exact (region_closed V q t v (fst h),region_closed W q t v (snd h)).
        + exact (@decidable_prod _ _ (region_decision V p) (region_decision W p)).
      - apply same_lower_cells. intros p r u q h. exact (u q h,inc q (u q h)). }
    exact (@isequiv_compose _ _ _ cv solid (@res17 D pr le weak rank both (region_member V) proj X) e).
  Defined.
  Definition full_joint_nested_base (solid : IsEquiv cv) (x y : X) :
    IsEquiv (@full_joint_const0 C D G B X U V W x y).
  Proof.
    revert y. apply isequiv_from_functor_sigma.
    assert (total : Contr {y : X & R (cn x) (cn y)}).
    { refine (contr_equiv' {t : co & R (cn x) t} _
       (Contr0 := comparison_functional17 pr le weak rank (@paths@{Set} X) (fun y => contr_basedpaths y) both (cn x))).
      exact (equiv_inverse (equiv_functor_sigma' (Build_Equiv _ _ cn (full_joint_intersection_unit solid))
        (fun _ => equiv_idmap _))). }
    exact (@isequiv_contr_contr _ _ (contr_basedpaths x) total _).
  Defined.
End Solid.

Print Assumptions full_joint_carried10.
Print Assumptions full_joint_nested_base.

