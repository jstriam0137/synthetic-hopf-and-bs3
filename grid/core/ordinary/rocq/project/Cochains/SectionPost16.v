(** The height-16 operation and restriction are retained. A single structural
    constant path over the universal source region supplies all regional paths. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.CochainMatching Cochains.SectionRestriction Cochains.CoefficientConstant.
From SyntheticHopf Require Export Cochains.TerminalStructuralAction16.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.
Local Unset Universe Polymorphism.
Definition terminal_path_combine {A B : Type0} (f : A -> B) {a b c : A}
  (q : a = b) (k : b = c) {z : B} (p : z = f a) (pq : z = f b) (t : f b = f c)
  (hp : p @ ap f q = pq) (ht : ap f k = t) :
  (p @ ap f (q @ k)) @ 1 = pq @ t.
Proof.
  exact (concat_p1 _ @ whiskerL p (ap_pp f q k) @ concat_p_pp p (ap f q) (ap f k) @ (hp @@ ht)).
Defined.

Section Post.
  Context {C : Type0} (pr le : C -> C -> Type0)
    (weak : forall p q, pr p q -> le p q) (rank : C -> nat).
  Local Notation Reg := (C -> Type0).
  Local Notation Below := (proper_region pr).


  Local Notation post := (Cochains.TerminalStructuralAction16.post16 pr le weak rank).
  Local Notation beta := (Cochains.TerminalStructuralAction16.post_restrict16 pr le weak rank).
  Context `{Funext}.
  Local Definition universal : Reg := fun _ => Unit.
  Local Definition to_universal (U : Reg) (p : C) (_ : U p) : universal p := tt.
  Definition post_constant16_all {A B : Type0} (f : A -> B) (x : A)
    : post universal f (const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank universal x) = const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank universal (f x)
    .
  Proof.
    apply (path_sigma' _ (post_constant15 pr le weak rank universal f x)).
    apply path_forall. intro p.
    refine (transport_forall_constant _ _ _ @ _).
    apply path_forall. intro r.
    refine (transport_forall_constant _ _ _ @ _).
    apply path_forall. intro u.
    refine (transport_forall_constant _ _ _ @ _).
    exact (transport_constant_cell
      (@res15@{Set Set Set Set Set} C pr le weak rank (Below p) universal (include_faces pr le weak u) B)
      (@const15@{Set Set Set Set Set} C pr le weak rank (Below p) B)
      (post_constant15 pr le weak rank universal f x) (f x)
      (post_restrict15 pr le weak rank (include_faces pr le weak u) f
        (const15@{Set Set Set Set Set} pr le weak rank universal x))
      (post_constant15 pr le weak rank (Below p) f x) idpath
      (coefficient_constant_naturality15 pr le weak rank (include_faces pr le weak u) f x)).
  Defined.
  Local Opaque post_constant16_all.
  Definition post_constant16 {A B : Type0} (U : Reg) (f : A -> B) (x : A)
    : post U f (const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U x) =
      const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank U (f x) :=
    beta (to_universal U) f (const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank universal x)
    @ ap (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank U universal (to_universal U) B) (post_constant16_all f x).

  Definition beta_at_terminal {A B : Type0} {U V : Reg} (j : forall p, U p -> V p)
    (f : A -> B) (s : cochain16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank universal A) :
    beta j f ((@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank V universal (to_universal V) A) s)
      @ ap (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank U V j B) (beta (to_universal V) f s)
       = beta (to_universal U) f s :=
    @idpath@{Set} _ (beta (to_universal U) f s).
  Definition terminal_ap {A : Type0} {U V : Reg} (j : forall p, U p -> V p)
    {s t : cochain16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank universal A} (e : s = t) :
    ap (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank U V j A) (ap (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank V universal (to_universal V) A) e) =
    ap (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank U universal (to_universal U) A) e.
  Proof. destruct e. reflexivity. Defined.
  Definition coefficient_constant_naturality16 {A B : Type0} {U V : Reg}
    (j : forall p, U p -> V p) (f : A -> B) (x : A)
    : (beta j f (const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank V x)
        @ ap (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank U V j B) (post_constant16 V f x)) @ 1 = post_constant16 U f x.
  Proof.
    pose (origin := const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank universal x).
    pose (edge := post_constant16_all f x).
    exact (terminal_path_combine (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank U V j B)
      (beta (to_universal V) f origin) (ap (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank V universal (to_universal V) B) edge)
      (beta j f (const16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} pr le weak rank V x)) (beta (to_universal U) f origin)
      (ap (@res16@{Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set Set} C pr le weak rank U universal (to_universal U) B) edge) (beta_at_terminal j f origin) (terminal_ap j edge)).
  Defined.
End Post.
