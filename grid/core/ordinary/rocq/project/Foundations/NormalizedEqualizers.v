(** Equalizer lifting retains the entire normalization square.  This is
    ordinary identity elimination, with no strict identity or UIP. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Foundations.NormalizedMaps.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition normalized_path_square {X S B : Type} (unit : X -> S) (constant : X -> B)
  {f g : NormalizedMap unit constant} (p : f = g) (x : X)
  : f.2 x @ ap (fun h => h.1 (unit x)) p = g.2 x.
Proof. destruct p. apply concat_p1. Defined.

Definition normalized_equalizer_transport {E D : Type} (a b : E -> D)
  {e0 e1 : E} (p : e0 = e1) {d : D}
  (alpha : d = a e0) (beta : d = b e0) (h : a e1 = b e1)
  (square : (alpha @ ap a p) @ h = beta @ ap b p)
  : transport (fun e => a e = b e) p (alpha^ @ beta) = h.
Proof.
  destruct p. cbn in square |- *. rewrite !concat_p1 in square.
  exact ((ap (fun q => alpha^ @ q) square)^ @ concat_V_pp alpha h).
Defined.

Section Equalizer.
  Context `{Funext} {X S E : Type} (unit : X -> S) (constant : X -> E)
    {I : Type} (D : I -> Type) (out : forall i, X -> D i)
    (left right : forall i, NormalizedMap constant (out i)).

  Definition NormalizedEqualizer := {e : E & forall i, (left i).1 e = (right i).1 e}.
  Definition equalizer_constant (x : X) : NormalizedEqualizer :=
    (constant x; fun i => ((left i).2 x)^ @ (right i).2 x).

  Definition EqualizerPacket :=
    {lower : NormalizedMap unit constant & forall i,
      compose_normalized unit constant (out i) lower (left i) =
      compose_normalized unit constant (out i) lower (right i)}.

  Definition assemble_equalizer (packet : EqualizerPacket)
    : NormalizedMap unit equalizer_constant.
  Proof.
    exists (fun s => ((packet.1.1 s;
      fun i => ap (fun h => h.1 s) (packet.2 i)) : NormalizedEqualizer)).
    intro x. apply (path_sigma' _ (packet.1.2 x)).
    apply path_forall. intro i.
    refine (transport_forall_constant _ _ _ @ _).
    apply normalized_equalizer_transport.
    exact (normalized_path_square unit (out i) (packet.2 i) x).
  Defined.

  Definition assemble_equalizer_chosen
    (edge : forall x i, (left i).1 (constant x) = (right i).1 (constant x))
    (agrees : forall x i, edge x i = ((left i).2 x)^ @ (right i).2 x)
    (packet : EqualizerPacket)
    : NormalizedMap unit (fun x => (constant x; edge x) : NormalizedEqualizer) :=
    ((assemble_equalizer packet).1; fun x =>
      path_sigma' _ 1 (path_forall _ _ (agrees x)) @ (assemble_equalizer packet).2 x).
End Equalizer.

