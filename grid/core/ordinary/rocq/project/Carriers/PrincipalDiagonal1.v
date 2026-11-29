From SyntheticHopf Require Import Carriers.CollageCanonical3 Cochains.SourceComparison3.
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Cochains.CochainMatching Cochains.RelationPaths Carriers.CollageBase Carriers.Collage3.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Definition native_principal {C : Type0} (le : C -> C -> Type0)
  (hp : forall p q, IsHProp (le p q)) (dec : forall p q, Decidable (le p q))
  (trans : forall p q r, le p q -> le q r -> le p r) (p : C) : DecidableRegion le :=
  Build_DecidableRegion C le (fun q => le q p) (fun q => hp q p) (fun q => dec q p)
    (fun q r => trans q r p).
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
  Definition principal_decode0 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : shadow0 G X U V) : @cochain0 C U X := tt.
  Definition principal_relation0 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : collage0 G X U V) : @rel0 C X X U (@paths@{Set} X) tt tt := tt.
  Definition principal_decode1 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : shadow1 G X U V) : cochain1 pr le weak rank U X :=
    (principal_decode0 U V j s.1;fun p r u =>
      let c := s.2 p r u (map_certificate le j u) in
      (c.1;ap (principal_decode0 (below p) (box p) (weakp p)) c.2)).
  Definition principal_match1 (p : C) (r : rank p = 0%nat) (x : X)
    (d : collage0 G X (below p) (box p)) (q : d = collage_const0 G X (below p) (box p) x) :
    let target := (collage_target0 G X (below p) (box p) d).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r (fun a b => b) in
    let lhs := ap (principal_decode0 (below p) (box p) (weakp p))
      (ap (collage_shadow0 G X (below p) (box p)) q) in
    {v : x = target.1 & transport_two (@rel0 C X X (below p) (@paths@{Set} X)) lhs target.2
      (principal_relation0 (below p) (box p) (weakp p) d) =
      @rc0 C X X (below p) (@paths@{Set} X) x target.1 v}.
  Proof. revert d q. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_relation1 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : collage1 G X U V) :
    rel1 pr le weak rank U (@paths@{Set} X)
      (principal_decode1 U V j (collage_shadow1 G X U V s))
      (res1 pr le weak rank j (collage_target1 G X U V s).1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) :=
    (principal_relation0 U V j s.1;fun p r u =>
      let a := map_certificate le j u in let c := s.2 p r u a in
      principal_match1 p r c.1 (@collage_res0 C C G X (below p) U (box p) V (face u) a s.1) c.2).
End Principal.
