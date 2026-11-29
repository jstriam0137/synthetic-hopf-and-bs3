(** Restrict only the source of a two-zone section. Its target is preserved
    literally, including all target cells. *)
From SyntheticHopf Require Import Carriers.Collage15 Cochains.SourceComparison8 Cochains.GradedSections.
Unset Allow StrictProp.
Local Set Universe Minimization ToSet.
Local Open Scope path_scope.
Section Cut.
  Context {C D:Type0} (G:CollageGeometry C D) (X:Type0).
  Local Notation Reg := (C->Type0).
  Local Notation le := (coll_le G).
  Local Notation P := (coll_pr G).
  Local Notation w := (coll_weak G).
  Local Notation rk := (coll_rank G).
  Definition collage_cut0 {U W:Reg} (j:forall p,U p->W p) V (s:collage0 G X W V) : collage0 G X U V := s.
  Definition shadow_cut0 {U W:Reg} (j:forall p,U p->W p) V (s:shadow0 G X W V) : shadow0 G X U V := tt.
  Definition collage_cut1 {U W:Reg} (j:forall p,U p->W p) V (s:collage1 G X W V) : collage1 G X U V :=
    (collage_cut0 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition shadow_cut1 {U W:Reg} (j:forall p,U p->W p) V (s:shadow1 G X W V) : shadow1 G X U V :=
    (shadow_cut0 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition collage_cut2 {U W:Reg} (j:forall p,U p->W p) V (s:collage2 G X W V) : collage2 G X U V :=
    (collage_cut1 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition shadow_cut2 {U W:Reg} (j:forall p,U p->W p) V (s:shadow2 G X W V) : shadow2 G X U V :=
    (shadow_cut1 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition collage_cut3 {U W:Reg} (j:forall p,U p->W p) V (s:collage3 G X W V) : collage3 G X U V :=
    (collage_cut2 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition shadow_cut3 {U W:Reg} (j:forall p,U p->W p) V (s:shadow3 G X W V) : shadow3 G X U V :=
    (shadow_cut2 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition collage_cut4 {U W:Reg} (j:forall p,U p->W p) V (s:collage4 G X W V) : collage4 G X U V :=
    (collage_cut3 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition shadow_cut4 {U W:Reg} (j:forall p,U p->W p) V (s:shadow4 G X W V) : shadow4 G X U V :=
    (shadow_cut3 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition collage_cut5 {U W:Reg} (j:forall p,U p->W p) V (s:collage5 G X W V) : collage5 G X U V :=
    (collage_cut4 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition shadow_cut5 {U W:Reg} (j:forall p,U p->W p) V (s:shadow5 G X W V) : shadow5 G X U V :=
    (shadow_cut4 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition collage_cut6 {U W:Reg} (j:forall p,U p->W p) V (s:collage6 G X W V) : collage6 G X U V :=
    (collage_cut5 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition shadow_cut6 {U W:Reg} (j:forall p,U p->W p) V (s:shadow6 G X W V) : shadow6 G X U V :=
    (shadow_cut5 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition collage_cut7 {U W:Reg} (j:forall p,U p->W p) V (s:collage7 G X W V) : collage7 G X U V :=
    (collage_cut6 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition shadow_cut7 {U W:Reg} (j:forall p,U p->W p) V (s:shadow7 G X W V) : shadow7 G X U V :=
    (shadow_cut6 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition collage_cut8 {U W:Reg} (j:forall p,U p->W p) V (s:collage8 G X W V) : collage8 G X U V :=
    (collage_cut7 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition shadow_cut8 {U W:Reg} (j:forall p,U p->W p) V (s:shadow8 G X W V) : shadow8 G X U V :=
    (shadow_cut7 j V s.1;fun p r u a => s.2 p r (map_certificate le j u) a).
  Definition source_cut_link {U W:Reg} (j:forall p,U p->W p) V (v:cochain8 P le w rk W X)
    (c:collage8 G X W V) (link:shadow_lift8 G X W V v=collage_shadow8 G X W V c) :
    shadow_lift8 G X U V (res8 P le w rk j v)=collage_shadow8 G X U V (collage_cut8 j V c) :=
    ap (shadow_cut8 j V) link.
End Cut.
