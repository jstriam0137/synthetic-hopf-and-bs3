(** The concrete equalizer constructor used by the carrier tower is an
    equivalence.  This connects its actual proof terms to the universal
    property, rather than introducing a second independent constructor. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Foundations.NormalizedMaps Foundations.NormalizedEqualizers
  Foundations.NormalizedPathEquiv Foundations.NormalizedSigma Cochains.EqualizerUniversal.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition normalized_path_view {X S B : Type}
  (unit : X -> S) (constant : X -> B)
  {f g : NormalizedMap unit constant} (p : f = g)
  : NormalizedHomotopy unit constant f g :=
  (fun s => ap (fun h => h.1 s) p;
   normalized_path_square unit constant p).

Definition normalized_path_view_agrees `{Funext} {X S B : Type}
  (unit : X -> S) (constant : X -> B)
  {f g : NormalizedMap unit constant} (p : f = g)
  : normalized_path_equiv unit constant f g p = normalized_path_view unit constant p.
Proof.
  destruct p.
  cbn [normalized_path_equiv normalized_path_view normalization_transport_equiv
    normalized_path_square functor_sigma].
  apply (path_sigma' _ 1). apply path_forall. intro x. apply concat_p1.
Defined.

Definition normalized_path_view_equiv `{Funext} {X S B : Type}
  (unit : X -> S) (constant : X -> B)
  (f g : NormalizedMap unit constant)
  : (f = g) <~> NormalizedHomotopy unit constant f g.
Proof.
  refine (Build_Equiv _ _ (normalized_path_view unit constant) _).
  exact (isequiv_homotopic (normalized_path_equiv unit constant f g)
    (normalized_path_view_agrees unit constant)).
Defined.

Definition normalized_equalizer_transport_isequiv {E D : Type} (a b : E -> D)
  {e0 e1 : E} (p : e0 = e1) {d : D}
  (alpha : d = a e0) (beta : d = b e0) (h : a e1 = b e1)
  : IsEquiv (normalized_equalizer_transport a b p alpha beta h).
Proof.
  destruct p. unfold normalized_equalizer_transport. cbn.
  pose (e1 := equiv_transport (fun q : d = a e0 => q @ h = beta @ 1) (concat_p1 alpha)).
  pose (e2 := equiv_transport (fun q : d = b e0 => alpha @ h = q) (concat_p1 beta)).
  pose (e3 := equiv_ap' (equiv_concat_l alpha^ (b e0)) (alpha @ h) beta).
  pose (e4 := equiv_path_inverse (alpha^ @ (alpha @ h)) (alpha^ @ beta)).
  pose (e5 := equiv_concat_r (concat_V_pp alpha h) (alpha^ @ beta)).
  exact (equiv_isequiv (e5 oE e4 oE e3 oE e2 oE e1)).
Defined.

Definition assemble_equalizer_equiv `{Funext} {X S E : Type}
  (unit : X -> S) (constant : X -> E) {I : Type}
  (D : I -> Type) (out : forall i, X -> D i)
  (left right : forall i, NormalizedMap constant (out i))
  : EqualizerPacket unit constant D out left right
      <~> NormalizedMap unit (equalizer_constant constant D out left right).
Proof.
  refine ((normalized_sigma_equiv unit
    (fun e => forall i, (left i).1 e = (right i).1 e) constant
    (fun x i => ((left i).2 x)^ @ (right i).2 x))^-1 oE _).
  apply equiv_functor_sigma_id. intro lower.
  transitivity (forall i,
    NormalizedHomotopy unit (out i)
      (compose_normalized unit constant (out i) lower (left i))
      (compose_normalized unit constant (out i) lower (right i))).
  { apply equiv_functor_forall_id. intro i. apply normalized_path_view_equiv. }
  refine (_ oE (equiv_sig_coind
    (fun i => forall s, (left i).1 (lower.1 s) = (right i).1 (lower.1 s))
    (fun i h => forall x, ((left i).2 x @ ap (left i).1 (lower.2 x)) @ h (unit x)
      = (right i).2 x @ ap (right i).1 (lower.2 x)))^-1).
  refine (equiv_functor_sigma' (equiv_flip _) _). intro h.
  refine (_ oE equiv_flip _).
  apply equiv_functor_forall_id. intro x.
  refine ((equiv_apD10 _ _ _)^-1 oE _).
  apply equiv_functor_forall_id. intro i.
  refine (equiv_concat_l (transport_forall_constant (C :=
    fun e i => (left i).1 e = (right i).1 e) (lower.2 x)
    (fun i => ((left i).2 x)^ @ (right i).2 x) i) (h i (unit x)) oE _).
  exact (Build_Equiv _ _
    (normalized_equalizer_transport (left i).1 (right i).1 (lower.2 x)
      ((left i).2 x) ((right i).2 x) (h i (unit x)))
    (normalized_equalizer_transport_isequiv (left i).1 (right i).1 (lower.2 x)
      ((left i).2 x) ((right i).2 x) (h i (unit x)))).
Defined.

Definition assemble_equalizer_equiv_computes `{Funext} {X S E : Type}
  (unit : X -> S) (constant : X -> E) {I : Type}
  (D : I -> Type) (out : forall i, X -> D i)
  (left right : forall i, NormalizedMap constant (out i))
  (packet : EqualizerPacket unit constant D out left right)
  : assemble_equalizer_equiv unit constant D out left right packet
      = assemble_equalizer unit constant D out left right packet := idpath.

Definition normalized_change_constant `{Funext} {X S E : Type}
  (unit : X -> S) (before after : X -> E) (change : forall x, after x = before x)
  : NormalizedMap unit before <~> NormalizedMap unit after.
Proof.
  apply equiv_functor_sigma_id. intro f.
  apply equiv_functor_forall_id. intro x.
  exact (equiv_concat_l (change x) (f (unit x))).
Defined.

Definition assemble_equalizer_chosen_equiv `{Funext} {X S E : Type}
  (unit : X -> S) (constant : X -> E) {I : Type}
  (D : I -> Type) (out : forall i, X -> D i)
  (left right : forall i, NormalizedMap constant (out i))
  (edge : forall x i, (left i).1 (constant x) = (right i).1 (constant x))
  (agrees : forall x i, edge x i = ((left i).2 x)^ @ (right i).2 x)
  : EqualizerPacket unit constant D out left right <~>
      NormalizedMap unit (fun x => (constant x; edge x)
        : NormalizedEqualizer constant D out left right) :=
  normalized_change_constant unit _ _
    (fun x => path_sigma' _ 1 (path_forall _ _ (agrees x))) oE
  assemble_equalizer_equiv unit constant D out left right.

Definition assemble_equalizer_chosen_equiv_computes `{Funext} {X S E : Type}
  (unit : X -> S) (constant : X -> E) {I : Type}
  (D : I -> Type) (out : forall i, X -> D i)
  (left right : forall i, NormalizedMap constant (out i))
  (edge : forall x i, (left i).1 (constant x) = (right i).1 (constant x))
  (agrees : forall x i, edge x i = ((left i).2 x)^ @ (right i).2 x)
  (packet : EqualizerPacket unit constant D out left right)
  : assemble_equalizer_chosen_equiv unit constant D out left right edge agrees packet
      = assemble_equalizer_chosen unit constant D out left right edge agrees packet := idpath.

