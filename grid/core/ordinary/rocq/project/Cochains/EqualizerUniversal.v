(** A dimension-independent universal property for normalized equalizers.
    Both directions retain the unit square and all higher path data. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Foundations.NormalizedMaps Foundations.NormalizedSigma
  Foundations.NormalizedPathEquiv Foundations.NormalizedEqualizers.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition equalizer_transport_equiv {E D : Type} (a b : E -> D)
  {e0 e1 : E} (p : e0 = e1) {d : D}
  (alpha : d = a e0) (beta : d = b e0) (h : a e1 = b e1)
  : (transport (fun e => a e = b e) p (alpha^ @ beta) = h)
      <~> ((alpha @ ap a p) @ h = beta @ ap b p).
Proof.
  destruct p. cbn. rewrite !concat_p1.
  exact (equiv_path_inverse _ _ oE equiv_moveL_Mp h beta alpha).
Defined.

Definition normalized_equalizer_equiv `{Funext} {X S E : Type}
  (unit : X -> S) (constant : X -> E) {I : Type}
  (D : I -> Type) (out : forall i, X -> D i)
  (left right : forall i, NormalizedMap constant (out i))
  : NormalizedMap unit (equalizer_constant constant D out left right)
      <~> EqualizerPacket unit constant D out left right.
Proof.
  refine (_ oE normalized_sigma_equiv unit
    (fun e => forall i, (left i).1 e = (right i).1 e) constant
    (fun x i => ((left i).2 x)^ @ (right i).2 x)).
  apply equiv_functor_sigma_id. intro lower.
  unfold NormalizedSection.
  transitivity {h : forall i s, (left i).1 (lower.1 s) = (right i).1 (lower.1 s) &
    forall i x, ((left i).2 x @ ap (left i).1 (lower.2 x)) @ h i (unit x)
      = (right i).2 x @ ap (right i).1 (lower.2 x)}.
  { refine (equiv_functor_sigma'
      (equiv_flip (fun s i => (left i).1 (lower.1 s) = (right i).1 (lower.1 s))) _).
    intro h. refine (equiv_flip _ oE _).
    apply equiv_functor_forall_id. intro x.
    refine (_ oE equiv_apD10 _ _ _).
    apply equiv_functor_forall_id. intro i.
    refine (equalizer_transport_equiv (left i).1 (right i).1 (lower.2 x)
      ((left i).2 x) ((right i).2 x) (h (unit x) i) oE _).
    exact (equiv_concat_l (transport_forall_constant (C :=
      fun e i => (left i).1 e = (right i).1 e) (lower.2 x)
      (fun i => ((left i).2 x)^ @ (right i).2 x) i)^ (h (unit x) i)). }
  refine (_ oE equiv_sig_coind
    (fun i => forall s, (left i).1 (lower.1 s) = (right i).1 (lower.1 s))
    (fun i h => forall x, ((left i).2 x @ ap (left i).1 (lower.2 x)) @ h (unit x)
      = (right i).2 x @ ap (right i).1 (lower.2 x))).
  apply equiv_functor_forall_id. intro i.
  exact (equiv_inverse (normalized_path_equiv unit (out i)
    (compose_normalized unit constant (out i) lower (left i))
    (compose_normalized unit constant (out i) lower (right i)))).
Defined.

