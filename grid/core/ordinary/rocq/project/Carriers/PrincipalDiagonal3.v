From SyntheticHopf Require Export Carriers.PrincipalDiagonal1.
From SyntheticHopf Require Import Carriers.Collage3 Carriers.CollageCanonical3 Carriers.CollageBase Cochains.RelationPaths Cochains.GradedSections Cochains.CochainMatching.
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
  Definition principal_decode2 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : shadow2 G X U V) : cochain2 pr le weak rank U X :=
    (principal_decode1 pr le weak rank hp dec trans X U V j s.1;fun p r u =>
      let c := s.2 p r u (map_certificate le j u) in
      (c.1;ap (principal_decode1 pr le weak rank hp dec trans X (below p) (box p) (weakp p)) c.2)).
  Definition principal_match2 (p : C) (r : rank p = 1%nat) (x : X)
    (d : collage1 G X (below p) (box p)) (q : d = collage_const1 G X (below p) (box p) x) :
    let target := (collage_target1 G X (below p) (box p) d).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r (fun a b => b) in
    let lhs := ap (principal_decode1 pr le weak rank hp dec trans X (below p) (box p) (weakp p))
      (ap (collage_shadow1 G X (below p) (box p)) q) in
    {v : x = target.1 & transport_two (rel1 pr le weak rank (below p) (@paths@{Set} X)) lhs target.2
      (principal_relation1 pr le weak rank hp dec trans X (below p) (box p) (weakp p) d) =
      rc1 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d q. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_relation2 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : collage2 G X U V) :
    rel2 pr le weak rank U (@paths@{Set} X)
      (principal_decode2 U V j (collage_shadow2 G X U V s))
      (res2 pr le weak rank j (collage_target2 G X U V s).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) :=
    (principal_relation1 pr le weak rank hp dec trans X U V j s.1;fun p r u =>
      let a := map_certificate le j u in let c := s.2 p r u a in
      principal_match2 p r c.1 (@collage_res1 C C G X (below p) U (box p) V (face u) a s.1) c.2).
  Definition principal_decode3 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : shadow3 G X U V) : cochain3 pr le weak rank U X :=
    (principal_decode2 U V j s.1;fun p r u =>
      let c := s.2 p r u (map_certificate le j u) in
      (c.1;ap (principal_decode2 (below p) (box p) (weakp p)) c.2)).
  Definition principal_match3 (p : C) (r : rank p = 2%nat) (x : X)
    (d : collage2 G X (below p) (box p)) (q : d = collage_const2 G X (below p) (box p) x) :
    let target := (collage_target2 G X (below p) (box p) d).1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r (fun a b => b) in
    let lhs := ap (principal_decode2 (below p) (box p) (weakp p))
      (ap (collage_shadow2 G X (below p) (box p)) q) in
    {v : x = target.1 & transport_two (rel2 pr le weak rank (below p) (@paths@{Set} X)) lhs target.2
      (principal_relation2 (below p) (box p) (weakp p) d) =
      rc2 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d q. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_relation3 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : collage3 G X U V) :
    rel3 pr le weak rank U (@paths@{Set} X)
      (principal_decode3 U V j (collage_shadow3 G X U V s))
      (res3 pr le weak rank j (collage_target3 G X U V s).1.1.1.1.1.1.1.1.1.1.1.1.1.1) :=
    (principal_relation2 U V j s.1;fun p r u =>
      let a := map_certificate le j u in let c := s.2 p r u a in
      principal_match3 p r c.1 (@collage_res2 C C G X (below p) U (box p) V (face u) a s.1) c.2).
End Principal.
