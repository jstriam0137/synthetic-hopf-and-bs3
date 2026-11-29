(** Change of input for the existing normalized equalizer assembler.
    The intermediate square presentation keeps both the edge at each
    argument and its compatibility with the entire normalization path. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Foundations.NormalizedMaps Foundations.NormalizedEqualizers
  Foundations.NormalizedPathEquiv Cochains.EqualizerAssemblyEquiv.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition pull_normalized {X S T B : Type} (r : S -> T) (u : X -> S) (c : X -> B)
  (f : NormalizedMap (r o u) c) : NormalizedMap u c :=
  (fun s => f.1 (r s); f.2).

Definition pull_normalized_homotopy {X S T B : Type} (r : S -> T) (u : X -> S)
  (c : X -> B) {f g : NormalizedMap (r o u) c}
  (h : NormalizedHomotopy (r o u) c f g) :
  NormalizedHomotopy u c (pull_normalized r u c f) (pull_normalized r u c g) :=
  (fun s => h.1 (r s); h.2).

Definition pull_normalized_view {X S T B : Type} (r : S -> T) (u : X -> S)
  (c : X -> B) {f g : NormalizedMap (r o u) c} (p : f = g) :
  normalized_path_view u c (ap (pull_normalized r u c) p) =
    pull_normalized_homotopy r u c (normalized_path_view (r o u) c p).
Proof. destruct p. reflexivity. Defined.

Section Equalizer.
  Context `{Funext} {X E : Type} (ce : X -> E) {I : Type}
    (D : I -> Type) (out : forall i, X -> D i)
    (left right : forall i, NormalizedMap ce (out i))
    (edge : forall x i, (left i).1 (ce x) = (right i).1 (ce x))
    (agrees : forall x i, edge x i = ((left i).2 x)^ @ (right i).2 x).
  Local Notation Eqz := (NormalizedEqualizer ce D out left right).
  Local Notation eqconst := (fun x => (ce x;edge x) : Eqz).

  Definition EqualizerSquares {S : Type} (u : X -> S) (lower : NormalizedMap u ce) :=
    forall i, NormalizedHomotopy u (out i)
      (compose_normalized u ce (out i) lower (left i))
      (compose_normalized u ce (out i) lower (right i)).

  Definition assemble_equalizer_squares {S : Type} (u : X -> S) (lower : NormalizedMap u ce)
    (squares : EqualizerSquares u lower) : NormalizedMap u eqconst.
  Proof.
    exists (fun s => ((lower.1 s; fun i => (squares i).1 s) : Eqz)).
    intro x. refine (path_sigma' _ 1 (path_forall _ _ (agrees x)) @ _).
    apply (path_sigma' _ (lower.2 x)). apply path_forall. intro i.
    refine (transport_forall_constant _ _ _ @ _).
    exact (normalized_equalizer_transport (left i).1 (right i).1 (lower.2 x)
      ((left i).2 x) ((right i).2 x) ((squares i).1 (u x)) ((squares i).2 x)).
  Defined.

  Definition assembled_squares_compute {S : Type} (u : X -> S)
    (packet : EqualizerPacket u ce D out left right) :
    assemble_equalizer_squares u packet.1 (fun i => normalized_path_view u (out i) (packet.2 i))
      = assemble_equalizer_chosen u ce D out left right edge agrees packet := idpath.

  Context {S T : Type} (r : S -> T) (u : X -> S).
  Definition pull_equalizer_packet (packet : EqualizerPacket (r o u) ce D out left right) :
    EqualizerPacket u ce D out left right :=
    (pull_normalized r u ce packet.1; fun i => ap (pull_normalized r u (out i)) (packet.2 i)).

  Definition pull_assembled_equalizer (packet : EqualizerPacket (r o u) ce D out left right) :
    assemble_equalizer_chosen u ce D out left right edge agrees (pull_equalizer_packet packet)
      = pull_normalized r u eqconst (assemble_equalizer_chosen (r o u) ce D out left right
          edge agrees packet).
  Proof.
    exact (ap (assemble_equalizer_squares u (pull_normalized r u ce packet.1))
      (path_forall _ _ (fun i => pull_normalized_view r u (out i) (packet.2 i)))).
  Defined.
End Equalizer.

