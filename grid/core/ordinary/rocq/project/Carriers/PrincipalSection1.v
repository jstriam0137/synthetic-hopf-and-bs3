From SyntheticHopf Require Export Carriers.PrincipalDiagonal1 Cochains.SourceComparison3.
From SyntheticHopf Require Import Carriers.CollageCanonical3 Carriers.CollageBase Carriers.Collage3 Cochains.RelationPaths Cochains.GradedSections Cochains.CochainMatching.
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
  Definition principal_section0 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p) (s : @cochain0 C U X) : @rel0 C X X U (@paths@{Set} X) tt s := tt.
  Definition principal_section_match1 (p : C) (x : X) (d : @cochain0 C (below p) X) (w : d = @const0 C (below p) X x) :
    let lhs := ap (principal_decode0 pr le weak rank hp dec trans X (below p) (box p) (weakp p))
      (ap (shadow_lift0 G X (below p) (box p)) w) in
    {v : x = x & transport_two (@rel0 C X X (below p) (@paths@{Set} X)) lhs w
      (principal_section0 (below p) (box p) (weakp p) d) = @rc0 C X X (below p) (@paths@{Set} X) x x v}.
  Proof. revert d w. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_section1 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : cochain1 pr le weak rank U X) :
    rel1 pr le weak rank U (@paths@{Set} X)
      (principal_decode1 pr le weak rank hp dec trans X U V j (shadow_lift1 G X U V s)) s :=
    (principal_section0 U V j s.1;fun p r u => let c := s.2 p r u in
      principal_section_match1 p c.1 (@res0 C (below p) U (face u) X s.1) c.2).
End Principal.
