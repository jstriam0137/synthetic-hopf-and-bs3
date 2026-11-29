(** Native vertex and higher-cell sampling in the two-zone section.
    Every chosen source value is the target cochain's actual cell value.
    A target equivalence on the local solid box lifts its path. *)
From SyntheticHopf Require Import Carriers.CollageInversion3.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Definition collage_native_geometry {C : Type0} (pr le : C -> C -> Type0)
  (weak : forall p q, pr p q -> le p q) (rank : C -> nat) (K : C -> DecidableRegion le) :
  CollageGeometry C C := Build_CollageGeometry C C pr le weak rank pr le weak rank K.
Definition collage_sample_path {X Y : Type} (f : X <~> Y) (sample : Y -> X)
  (keep : forall x, sample (f x) = x) (s : Y) : s = f (sample s) :=
  equiv_ind f (fun t => t = f (sample t)) (fun x => ap f (keep x)^) s.
Section Native.
  Context `{Funext} {C : Type0} (pr le : C -> C -> Type0) (weak : forall p q, pr p q -> le p q)
    (rank : C -> nat) (ident : forall p, le p p) (K : C -> DecidableRegion le) (X : Type0)
    (solid : forall p, IsEquiv (@const17 C pr le weak rank (region_member (K p)) X)).
  Local Notation G := (collage_native_geometry pr le weak rank K).
  Local Notation cert := (certificate le).
  Local Notation below := (proper_region pr).
  Local Notation face u := (include_faces pr le weak u).
  Local Notation F U := (forall p, U p -> cert (region_member (K p)) p).
  Local Notation sec V := (region_sections17 pr le weak rank X V : Type0).
  Local Notation re := (restrict_region_sections17 pr le weak rank X).
  Local Notation unit p := (Build_Equiv _ _ (@const17 C pr le weak rank (region_member (K p)) X) (solid p)).
  Definition native_cell1 (p : C) (r : rank p = 0%nat) (fb : F (below p))
    (v : cert (region_member (K p)) p) (s : sec (K p)) :
    {x : X & s = collage_const0 G X (below p) (K p) x}.
  Proof.
    pose (sample := fun t : sec (K p) => (t.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r v).1).
    exists (sample s).

    exact (collage_sample_path (unit p) sample (fun _ => idpath) s).
  Defined.
  Definition native_section1 (U : C -> Type0) V (f : F U) (s : sec V) : collage1 G X U V :=
    (s;fun p r u a => native_cell1 p r (fun q h => f q (face u q h)) (f p (u p (ident p))) (re a s)).
  Definition native_cut1 {U W : C -> Type0} (i : forall p, U p -> W p) {A B} (j : region_inclusion A B)
    (f : F W) (s : sec B) : collage_res1 G X i j (native_section1 W B f s) =
      native_section1 U A (fun p u => f p (i p u)) (re j s) := idpath.
  Definition native_cell2 (p : C) (r : rank p = 1%nat) (fb : F (below p))
    (v : cert (region_member (K p)) p) (s : sec (K p)) :
    {x : X & (native_section1 (below p) (K p) fb s) = collage_const1 G X (below p) (K p) x}.
  Proof.
    pose (sample := fun t : sec (K p) => (t.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r v).1).
    exists (sample s).
    apply (equiv_inj (Build_Equiv _ _ (collage_target1 G X (below p) (K p)) (collage_target_equiv1 G X solid (below p) (K p)))).
    exact (collage_sample_path (unit p) sample (fun _ => idpath) s).
  Defined.
  Definition native_section2 (U : C -> Type0) V (f : F U) (s : sec V) : collage2 G X U V :=
    ((native_section1 U V f s);fun p r u a => native_cell2 p r (fun q h => f q (face u q h)) (f p (u p (ident p))) (re a s)).
  Definition native_cut2 {U W : C -> Type0} (i : forall p, U p -> W p) {A B} (j : region_inclusion A B)
    (f : F W) (s : sec B) : collage_res2 G X i j (native_section2 W B f s) =
      native_section2 U A (fun p u => f p (i p u)) (re j s) := idpath.
  Definition native_cell3 (p : C) (r : rank p = 2%nat) (fb : F (below p))
    (v : cert (region_member (K p)) p) (s : sec (K p)) :
    {x : X & (native_section2 (below p) (K p) fb s) = collage_const2 G X (below p) (K p) x}.
  Proof.
    pose (sample := fun t : sec (K p) => (t.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 p r v).1).
    exists (sample s).
    apply (equiv_inj (Build_Equiv _ _ (collage_target2 G X (below p) (K p)) (collage_target_equiv2 G X solid (below p) (K p)))).
    exact (collage_sample_path (unit p) sample (fun _ => idpath) s).
  Defined.
  Definition native_section3 (U : C -> Type0) V (f : F U) (s : sec V) : collage3 G X U V :=
    ((native_section2 U V f s);fun p r u a => native_cell3 p r (fun q h => f q (face u q h)) (f p (u p (ident p))) (re a s)).
  Definition native_cut3 {U W : C -> Type0} (i : forall p, U p -> W p) {A B} (j : region_inclusion A B)
    (f : F W) (s : sec B) : collage_res3 G X i j (native_section3 W B f s) =
      native_section3 U A (fun p u => f p (i p u)) (re j s) := idpath.
End Native.
