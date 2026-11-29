From SyntheticHopf Require Export Carriers.PrincipalDiagonal8 Carriers.PrincipalSection7 Cochains.SourceComparison8.
From SyntheticHopf Require Import Carriers.CollageCanonical3 Carriers.CollageBase Carriers.Collage15 Cochains.RelationPaths Cochains.GradedSections Cochains.CochainMatching.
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
  Definition principal_section_match8 (p : C) (x : X) (d : cochain7 pr le weak rank (below p) X) (w : d = @const7 C pr le weak rank (below p) X x) :
    let lhs := ap (principal_decode7 pr le weak rank hp dec trans X (below p) (box p) (weakp p))
      (ap (shadow_lift7 G X (below p) (box p)) w) in
    {v : x = x & transport_two (rel7 pr le weak rank (below p) (@paths@{Set} X)) lhs w
      (principal_section7 pr le weak rank hp dec trans X (below p) (box p) (weakp p) d) = rc7 pr le weak rank (below p) (@paths@{Set} X) v}.
  Proof. revert d w. apply paths_ind_r. exact (1;1). Defined.
  Definition principal_section8 (U : Reg) (V : Amb) (j : forall p, U p -> region_member V p)
    (s : cochain8 pr le weak rank U X) :
    rel8 pr le weak rank U (@paths@{Set} X)
      (principal_decode8 pr le weak rank hp dec trans X U V j (shadow_lift8 G X U V s)) s :=
    (principal_section7 pr le weak rank hp dec trans X U V j s.1;fun p r u => let c := s.2 p r u in
      principal_section_match8 p c.1 (res7 pr le weak rank (face u) s.1) c.2).
End Principal.
