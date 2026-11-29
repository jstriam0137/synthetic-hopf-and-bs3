From SyntheticHopf Require Export Carriers.PrincipalDiagonal3.
From SyntheticHopf Require Import Carriers.Collage7 Carriers.CollageCanonical3 Carriers.CollageBase Cochains.RelationPaths Cochains.GradedSections Cochains.CochainMatching.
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
  Definition principal_decode4 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : shadow4 G X U V) : cochain4 pr le weak rank U X :=
    (principal_decode3 pr le weak rank hp dec trans X U V j s.1;fun p r u =>
      let c := s.2 p r u (map_certificate le j u) in
      (c.1;ap (principal_decode3 pr le weak rank hp dec trans X (below p) (box p) (weakp p)) c.2)).
  Definition principal_match4 (p : C) (r : rank p = 3%nat) (x : X)
    (d : collage3 G X (below p) (box p)) (q : d = collage_const3 G X (below p) (box p) x) :
    let target := (collage_target3 G X (below p) (box p) d).1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r (fun a b => b) in
    let lhs := ap (principal_decode3 pr le weak rank hp dec trans X (below p) (box p) (weakp p))
      (ap (collage_shadow3 G X (below p) (box p)) q) in
    {v : x = target.1 & transport_two (rel3 pr le weak rank (below p) (@paths@{Set} X)) lhs target.2
      (principal_relation3 pr le weak rank hp dec trans X (below p) (box p) (weakp p) d) =
      rc3 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d q. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_relation4 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : collage4 G X U V) :
    rel4 pr le weak rank U (@paths@{Set} X)
      (principal_decode4 U V j (collage_shadow4 G X U V s))
      (res4 pr le weak rank j (collage_target4 G X U V s).1.1.1.1.1.1.1.1.1.1.1.1.1) :=
    (principal_relation3 pr le weak rank hp dec trans X U V j s.1;fun p r u =>
      let a := map_certificate le j u in let c := s.2 p r u a in
      principal_match4 p r c.1 (@collage_res3 C C G X (below p) U (box p) V (face u) a s.1) c.2).
  Definition principal_decode5 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : shadow5 G X U V) : cochain5 pr le weak rank U X :=
    (principal_decode4 U V j s.1;fun p r u =>
      let c := s.2 p r u (map_certificate le j u) in
      (c.1;ap (principal_decode4 (below p) (box p) (weakp p)) c.2)).
  Definition principal_match5 (p : C) (r : rank p = 4%nat) (x : X)
    (d : collage4 G X (below p) (box p)) (q : d = collage_const4 G X (below p) (box p) x) :
    let target := (collage_target4 G X (below p) (box p) d).1.1.1.1.1.1.1.1.1.1.1.1.2 p r (fun a b => b) in
    let lhs := ap (principal_decode4 (below p) (box p) (weakp p))
      (ap (collage_shadow4 G X (below p) (box p)) q) in
    {v : x = target.1 & transport_two (rel4 pr le weak rank (below p) (@paths@{Set} X)) lhs target.2
      (principal_relation4 (below p) (box p) (weakp p) d) =
      rc4 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d q. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_relation5 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : collage5 G X U V) :
    rel5 pr le weak rank U (@paths@{Set} X)
      (principal_decode5 U V j (collage_shadow5 G X U V s))
      (res5 pr le weak rank j (collage_target5 G X U V s).1.1.1.1.1.1.1.1.1.1.1.1) :=
    (principal_relation4 U V j s.1;fun p r u =>
      let a := map_certificate le j u in let c := s.2 p r u a in
      principal_match5 p r c.1 (@collage_res4 C C G X (below p) U (box p) V (face u) a s.1) c.2).
  Definition principal_decode6 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : shadow6 G X U V) : cochain6 pr le weak rank U X :=
    (principal_decode5 U V j s.1;fun p r u =>
      let c := s.2 p r u (map_certificate le j u) in
      (c.1;ap (principal_decode5 (below p) (box p) (weakp p)) c.2)).
  Definition principal_match6 (p : C) (r : rank p = 5%nat) (x : X)
    (d : collage5 G X (below p) (box p)) (q : d = collage_const5 G X (below p) (box p) x) :
    let target := (collage_target5 G X (below p) (box p) d).1.1.1.1.1.1.1.1.1.1.1.2 p r (fun a b => b) in
    let lhs := ap (principal_decode5 (below p) (box p) (weakp p))
      (ap (collage_shadow5 G X (below p) (box p)) q) in
    {v : x = target.1 & transport_two (rel5 pr le weak rank (below p) (@paths@{Set} X)) lhs target.2
      (principal_relation5 (below p) (box p) (weakp p) d) =
      rc5 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d q. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_relation6 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : collage6 G X U V) :
    rel6 pr le weak rank U (@paths@{Set} X)
      (principal_decode6 U V j (collage_shadow6 G X U V s))
      (res6 pr le weak rank j (collage_target6 G X U V s).1.1.1.1.1.1.1.1.1.1.1) :=
    (principal_relation5 U V j s.1;fun p r u =>
      let a := map_certificate le j u in let c := s.2 p r u a in
      principal_match6 p r c.1 (@collage_res5 C C G X (below p) U (box p) V (face u) a s.1) c.2).
  Definition principal_decode7 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : shadow7 G X U V) : cochain7 pr le weak rank U X :=
    (principal_decode6 U V j s.1;fun p r u =>
      let c := s.2 p r u (map_certificate le j u) in
      (c.1;ap (principal_decode6 (below p) (box p) (weakp p)) c.2)).
  Definition principal_match7 (p : C) (r : rank p = 6%nat) (x : X)
    (d : collage6 G X (below p) (box p)) (q : d = collage_const6 G X (below p) (box p) x) :
    let target := (collage_target6 G X (below p) (box p) d).1.1.1.1.1.1.1.1.1.1.2 p r (fun a b => b) in
    let lhs := ap (principal_decode6 (below p) (box p) (weakp p))
      (ap (collage_shadow6 G X (below p) (box p)) q) in
    {v : x = target.1 & transport_two (rel6 pr le weak rank (below p) (@paths@{Set} X)) lhs target.2
      (principal_relation6 (below p) (box p) (weakp p) d) =
      rc6 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d q. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_relation7 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : collage7 G X U V) :
    rel7 pr le weak rank U (@paths@{Set} X)
      (principal_decode7 U V j (collage_shadow7 G X U V s))
      (res7 pr le weak rank j (collage_target7 G X U V s).1.1.1.1.1.1.1.1.1.1) :=
    (principal_relation6 U V j s.1;fun p r u =>
      let a := map_certificate le j u in let c := s.2 p r u a in
      principal_match7 p r c.1 (@collage_res6 C C G X (below p) U (box p) V (face u) a s.1) c.2).
End Principal.
