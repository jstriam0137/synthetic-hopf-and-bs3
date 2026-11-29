(** Normalized maps preserve dependent sums.  This packages the complete
    unit paths, so later carrier layers can reuse the same universal
    property without a new dimension-specific coherence calculation. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Foundations.NormalizedMaps.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition normalized_sigma_equiv `{Funext} {X S E : Type}
  (unit : X -> S) (P : E -> Type) (constant : X -> E)
  (edge : forall x, P (constant x))
  : NormalizedMap unit (fun x => (constant x; edge x))
      <~> {lower : NormalizedMap unit constant &
        NormalizedSection unit (fun s => P (lower.1 s))
          (fun x => transport P (lower.2 x) (edge x))}.
Proof.
  unfold NormalizedMap, NormalizedSection.
  transitivity {f : S -> E & {g : forall s, P (f s) &
    forall x, (constant x; edge x) = (f (unit x); g (unit x))}}.
  { refine ((equiv_sigma_assoc (fun f : S -> E => forall s, P (f s))
      (fun fg => forall x, (constant x; edge x) =
        (fg.1 (unit x); fg.2 (unit x))))^-1 oE _).
    refine (equiv_functor_sigma' (equiv_sig_coind (fun _ : S => E)
      (fun _ => P))^-1 (fun _ => equiv_idmap _)). }
  transitivity {f : S -> E & {g : forall s, P (f s) &
    forall x, {k : constant x = f (unit x) &
      transport P k (edge x) = g (unit x)}}}.
  { apply equiv_functor_sigma_id. intro f.
    apply equiv_functor_sigma_id. intro g.
    apply equiv_functor_forall_id. intro x.
    exact (equiv_inverse (equiv_path_sigma P
      (constant x; edge x) (f (unit x); g (unit x)))). }
  transitivity {f : S -> E & {g : forall s, P (f s) &
    {k : forall x, constant x = f (unit x) &
      forall x, transport P (k x) (edge x) = g (unit x)}}}.
  { apply equiv_functor_sigma_id. intro f.
    apply equiv_functor_sigma_id. intro g.
    exact (equiv_inverse (equiv_sig_coind _ _)). }
  transitivity {f : S -> E & {k : forall x, constant x = f (unit x) &
    {g : forall s, P (f s) &
      forall x, transport P (k x) (edge x) = g (unit x)}}}.
  { apply equiv_functor_sigma_id. intro f. apply equiv_sigma_symm. }
  exact (equiv_sigma_assoc (fun f : S -> E => forall x, constant x = f (unit x))
    (fun lower => {g : forall s, P (lower.1 s) &
      forall x, transport P (lower.2 x) (edge x) = g (unit x)})).
Defined.

Definition normalized_sigma_forward `{Funext} {X S E : Type}
  (unit : X -> S) (P : E -> Type) (constant : X -> E)
  (edge : forall x, P (constant x))
  (f : NormalizedMap unit (fun x => (constant x; edge x)))
  : normalized_sigma_equiv unit P constant edge f =
    ((fun s => (f.1 s).1; fun x => (f.2 x)..1);
      (fun s => (f.1 s).2; fun x => (f.2 x)..2)) := idpath.

Definition normalized_sigma_backward `{Funext} {X S E : Type}
  (unit : X -> S) (P : E -> Type) (constant : X -> E)
  (edge : forall x, P (constant x))
  (lower : NormalizedMap unit constant)
  (upper : NormalizedSection unit (fun s => P (lower.1 s))
    (fun x => transport P (lower.2 x) (edge x)))
  : (normalized_sigma_equiv unit P constant edge)^-1 (lower;upper) =
      (fun s => (lower.1 s;upper.1 s); fun x => path_sigma' P (lower.2 x) (upper.2 x))
  := idpath.

