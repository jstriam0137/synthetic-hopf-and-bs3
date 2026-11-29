(** Coherence of restrictions is inherited from the hProp of inclusions.
    Section types and their path types are not assumed to be truncated. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.GradedSections Carriers.OctonionCarrierCore Cochains.SectionRestriction.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Definition predicate_inclusion {C : Type0} (U V : C -> Type0) := forall p, U p -> V p.

Definition path_predicate_inclusion `{Funext} {C : Type0} {U V : C -> Type0}
  {propV : forall p, IsHProp (V p)} (j k : predicate_inclusion U V) : j = k
  := path_forall _ _ (fun p => path_forall _ _
      (fun u => @path_ishprop _ (propV p) _ _)).

Global Instance ishprop_predicate_inclusion `{Funext} {C : Type0} {U V : C -> Type0}
  {propV : forall p, IsHProp (V p)} : IsHProp (predicate_inclusion U V).
Proof. apply hprop_allpath. exact (@path_predicate_inclusion _ C U V propV). Defined.

Section Restrictions.
  Context `{Funext} {C : Type0} (proper inclusive : C -> C -> Type0)
    (weaken : forall p q, proper p q -> inclusive p q) (rank : C -> nat) (X : Type0).
  Local Notation sec U := (cochain17 proper inclusive weaken rank U X).
  Local Definition res {U V : C -> Type0} (j : predicate_inclusion U V) :=
    @res17 C proper inclusive weaken rank U V j X.

  Definition restriction_path {U V : C -> Type0}
    {propV : forall p, IsHProp (V p)} (j k : predicate_inclusion U V) (s : sec V)
    : res j s = res k s := ap (fun h => res h s) (path_predicate_inclusion j k).

  Section Paths.
    Context {U V : C -> Type0} {propV : forall p, IsHProp (V p)}.
    Local Existing Instance propV.

    Definition restriction_path_identity (j : predicate_inclusion U V) (s : sec V)
      : restriction_path j j s = 1.
    Proof.
      unfold restriction_path.
      change (ap (fun h => res h s) (path_predicate_inclusion j j) =
              ap (fun h => res h s) (idpath j)).
      apply ap.
      apply path_ishprop.
    Defined.

    Definition restriction_path_composition (i j k : predicate_inclusion U V) (s : sec V)
      : restriction_path i j s @ restriction_path j k s =
        restriction_path i k s.
    Proof.
      unfold restriction_path.
      refine ((ap_pp (fun h => res h s) (path_predicate_inclusion i j)
        (path_predicate_inclusion j k))^ @ _). apply ap. apply path_ishprop.
    Defined.

    Definition restriction_path_inverse (j k : predicate_inclusion U V) (s : sec V)
      : (restriction_path j k s)^ = restriction_path k j s.
    Proof.
      unfold restriction_path.
      refine ((ap_V (fun h => res h s) (path_predicate_inclusion j k))^ @ _).
      apply ap. apply path_ishprop.
    Defined.

    Definition restriction_path_four_two (a b c d e f : predicate_inclusion U V) (s : sec V)
      : (restriction_path a b s @
          (restriction_path b c s @ restriction_path c d s)) @
          restriction_path d f s =
        restriction_path a e s @ restriction_path e f s.
    Proof.
      rewrite (restriction_path_composition b c d s).
      rewrite (restriction_path_composition a b d s).
      rewrite (restriction_path_composition a d f s).
      rewrite (restriction_path_composition a e f s).
      reflexivity.
    Defined.
  End Paths.

  Section Naturality.
    Context {U V W : C -> Type0} {propV : forall p, IsHProp (V p)}
      {propW : forall p, IsHProp (W p)}.
    Local Existing Instances propV propW.

    Definition restriction_path_source (i j : predicate_inclusion U V)
      (k : predicate_inclusion V W) (s : sec W)
      : restriction_path i j (res k s) =
        restriction_path (fun p u => k p (i p u)) (fun p u => k p (j p u)) s.
    Proof.
      unfold restriction_path.
      refine (ap_compose (fun h p u => k p (h p u)) (fun h => res h s) _ @ _).
      apply ap. apply path_ishprop.
    Defined.

    Definition restriction_path_target (k : predicate_inclusion U V)
      (i j : predicate_inclusion V W) (s : sec W)
      : ap (res k) (restriction_path i j s) =
        restriction_path (fun p u => i p (k p u)) (fun p u => j p (k p u)) s.
    Proof.
      unfold restriction_path.
      refine ((ap_compose (fun h => res h s) (res k) _)^ @ _).
      refine (ap_compose (fun h p u => h p (k p u)) (fun h => res h s) _ @ _).
      apply ap. apply path_ishprop.
    Defined.
  End Naturality.
End Restrictions.

