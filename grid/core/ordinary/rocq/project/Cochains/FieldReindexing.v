(** Suspension of a dependent family of boundary fields along a path of inclusions.
    The comparison is defined by ordinary path induction; no uniqueness of paths is used. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.FieldDescent.
Unset Allow StrictProp.
Local Open Scope path_scope.
Local Set Universe Minimization ToSet.

Section Reindexing.
  Context {I A P : Type} (index : P -> Type) (ambient local : P -> Type)
    (entries : forall p, ambient p -> Type) (use : forall i : I, forall p, local p -> ambient p)
    (base : I -> A) (bundle : A -> Type).
  Local Definition data_at i := forall p, index p -> forall u, entries p (use i p u).
  Context (pack : forall i, data_at i -> bundle (base i)).
  Local Definition restrict_field (s : forall p, index p -> forall v, entries p v) i
    : data_at i := fun p r u => s p r (use i p u).
  Section Along.
  Context {alpha beta : I} (e : alpha = beta).

  Definition reindex_section (s : forall p, index p -> forall v, entries p v) :
    transport bundle (ap base e) (pack alpha (restrict_field s alpha)) =
    pack beta (restrict_field s beta).
  Proof. destruct e. reflexivity. Defined.

  Definition reindex_pointwise (s : data_at alpha) :
    transport bundle (ap base e) (pack alpha s) =
    pack beta (fun p r u =>
      transport (entries p) (ap (fun i => use i p u) e) (s p r u)).
  Proof. destruct e. reflexivity. Defined.

  End Along.
  Context {alpha beta : I} (e : alpha = beta).

  Definition reindex_section_factor `{Funext} (s : forall p, index p -> forall v, entries p v) :
    reindex_section e s = reindex_pointwise e (restrict_field s alpha) @
      ap (pack beta) (path_forall _ _ (fun p => path_forall _ _ (fun r =>
        path_forall _ _ (fun u => apD (s p r) (ap (fun i => use i p u) e))))).
  Proof.
    destruct e. cbn [reindex_section reindex_pointwise ap apD concat transport].
    symmetry. refine (concat_1p _ @ _). exact (ap (ap (pack alpha)) (path_forall3_1 _)).
  Defined.

  Definition reindex_sigma (s : forall p, index p -> forall v, entries p v) :
    path_sigma' bundle (ap base e) (reindex_section e s) =
    ap (fun i => (base i; pack i (restrict_field s i))) e.
  Proof. destruct e. reflexivity. Defined.
End Reindexing.
