(** Structural constant preservation for a dependent cell field.
    The previous-stage square is retained explicitly. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Cochains.CochainMatching.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition transport_two_constant_path {A : Type} {a b c : A}
  (q : a = b) (r : a = c) (epsilon : b = c) (coherence : q @ epsilon = r)
  : transport_two (@paths A) q r (idpath a) = epsilon.
Proof. destruct coherence. destruct q, epsilon. reflexivity. Defined.

Definition transport_constant_cell {B A Y : Type} (res : B -> A) (constant : Y -> A)
  {b0 b1 : B} (p : b0 = b1) (y : Y) {a : A}
  (q : a = res b0) (r : a = constant y) (epsilon : res b1 = constant y)
  (coherence : (q @ ap res p) @ epsilon = r)
  : transport (fun b => {z : Y & res b = constant z}) p
      (y; transport_two (@paths A) q r (idpath a)) = (y;epsilon).
Proof.
  destruct p. cbn [transport ap] in *.
  apply (path_sigma' _ 1).
  apply (transport_two_constant_path q r epsilon).
  exact ((ap (fun k => k @ epsilon) (concat_p1 q))^ @ coherence).
Defined.

