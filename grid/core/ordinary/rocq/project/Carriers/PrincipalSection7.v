From SyntheticHopf Require Export Carriers.PrincipalDiagonal7 Carriers.PrincipalSection3 Cochains.SourceComparison7.
From SyntheticHopf Require Import Carriers.CollageCanonical3 Carriers.CollageBase Carriers.Collage7 Cochains.RelationPaths Cochains.GradedSections Cochains.CochainMatching.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Section Principal.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0) (weak : forall p q, pr p q -> le p q)
    (rank : C -> nat) (hp : forall p q, IsHProp (le p q)) (dec : forall p q, Decidable (le p q))
    (trans : forall p q r, le p q -> le q r -> le p r) (X : Type0).
  Local Notation box := (native_principal le hp dec trans).
  Local Notation G := (collage_native_geometry pr le weak rank box).
  Local Notation below := (proper_region pr).
  Local Notation cert := (certificate le).
  Local Notation face u := (include_faces pr le weak u).
  Local Notation weakp p := (fun q => weak q p).
  Local Notation Reg := (C -> Type0).
  Local Notation Amb := (DecidableRegion le).
  Definition principal_section_match4 (p : C) (x : X) (d : cochain3 pr le weak rank (below p) X) (w : d = @const3 C pr le weak rank (below p) X x) :
    let lhs := ap (principal_decode3 pr le weak rank hp dec trans X (below p) (box p) (weakp p))
      (ap (shadow_lift3 G X (below p) (box p)) w) in
    {v : x = x & transport_two (rel3 pr le weak rank (below p) (@paths@{Set} X)) lhs w
      (principal_section3 pr le weak rank hp dec trans X (below p) (box p) (weakp p) d) = rc3 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d w. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_section4 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : cochain4 pr le weak rank U X) :
    rel4 pr le weak rank U (@paths@{Set} X)
      (principal_decode4 pr le weak rank hp dec trans X U V j (shadow_lift4 G X U V s)) s :=
    (principal_section3 pr le weak rank hp dec trans X U V j s.1;fun p r u => let c := s.2 p r u in
      principal_section_match4 p c.1 (res3 pr le weak rank (face u) s.1) c.2).
  Definition principal_section_match5 (p : C) (x : X) (d : cochain4 pr le weak rank (below p) X) (w : d = @const4 C pr le weak rank (below p) X x) :
    let lhs := ap (principal_decode4 pr le weak rank hp dec trans X (below p) (box p) (weakp p))
      (ap (shadow_lift4 G X (below p) (box p)) w) in
    {v : x = x & transport_two (rel4 pr le weak rank (below p) (@paths@{Set} X)) lhs w
      (principal_section4 (below p) (box p) (weakp p) d) = rc4 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d w. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_section5 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : cochain5 pr le weak rank U X) :
    rel5 pr le weak rank U (@paths@{Set} X)
      (principal_decode5 pr le weak rank hp dec trans X U V j (shadow_lift5 G X U V s)) s :=
    (principal_section4 U V j s.1;fun p r u => let c := s.2 p r u in
      principal_section_match5 p c.1 (res4 pr le weak rank (face u) s.1) c.2).
  Definition principal_section_match6 (p : C) (x : X) (d : cochain5 pr le weak rank (below p) X) (w : d = @const5 C pr le weak rank (below p) X x) :
    let lhs := ap (principal_decode5 pr le weak rank hp dec trans X (below p) (box p) (weakp p))
      (ap (shadow_lift5 G X (below p) (box p)) w) in
    {v : x = x & transport_two (rel5 pr le weak rank (below p) (@paths@{Set} X)) lhs w
      (principal_section5 (below p) (box p) (weakp p) d) = rc5 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d w. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_section6 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : cochain6 pr le weak rank U X) :
    rel6 pr le weak rank U (@paths@{Set} X)
      (principal_decode6 pr le weak rank hp dec trans X U V j (shadow_lift6 G X U V s)) s :=
    (principal_section5 U V j s.1;fun p r u => let c := s.2 p r u in
      principal_section_match6 p c.1 (res5 pr le weak rank (face u) s.1) c.2).
  Definition principal_section_match7 (p : C) (x : X) (d : cochain6 pr le weak rank (below p) X) (w : d = @const6 C pr le weak rank (below p) X x) :
    let lhs := ap (principal_decode6 pr le weak rank hp dec trans X (below p) (box p) (weakp p))
      (ap (shadow_lift6 G X (below p) (box p)) w) in
    {v : x = x & transport_two (rel6 pr le weak rank (below p) (@paths@{Set} X)) lhs w
      (principal_section6 (below p) (box p) (weakp p) d) = rc6 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d w. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_section7 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : cochain7 pr le weak rank U X) :
    rel7 pr le weak rank U (@paths@{Set} X)
      (principal_decode7 pr le weak rank hp dec trans X U V j (shadow_lift7 G X U V s)) s :=
    (principal_section6 U V j s.1;fun p r u => let c := s.2 p r u in
      principal_section_match7 p c.1 (res6 pr le weak rank (face u) s.1) c.2).
End Principal.
