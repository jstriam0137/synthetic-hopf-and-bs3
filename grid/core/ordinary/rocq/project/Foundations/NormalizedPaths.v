(** Ordinary paths of normalized maps, with their complete unit square. *)
From HoTT Require Import Basics Types.
From SyntheticHopf Require Import Foundations.NormalizedMaps.
Unset Allow StrictProp.
Local Open Scope path_scope.

Definition path_normalized_map `{Funext} {X S B : Type}
  (unit : X -> S) (constant : X -> B)
  (f g : NormalizedMap unit constant) (h : f.1 == g.1)
  (square : forall x, f.2 x @ h (unit x) = g.2 x) : f = g.
Proof.
  destruct f as [f k], g as [g l]. cbn in h, square.
  revert h square. equiv_intro (@apD10 S (fun _ => B) f g) h.
  destruct h. cbn. intro square.
  apply (path_sigma' _ 1). apply path_forall. intro x.
  exact ((concat_p1 (k x))^ @ square x).
Defined.

Definition path_sigma_vertical_pp {A : Type} {P : A -> Type}
  {a : A} {u v w : P a} (p : u = v) (q : v = w)
  : path_sigma' P 1 p @ path_sigma' P 1 q = path_sigma' P 1 (p @ q).
Proof. destruct p, q. reflexivity. Defined.

Definition path_forall3_pp `{Funext} {I : Type} {A : I -> Type}
  {B : forall i, A i -> Type} {D : forall i a, B i a -> Type}
  (f g h : forall i a b, D i a b)
  (p : forall i a b, f i a b = g i a b)
  (q : forall i a b, g i a b = h i a b)
  : path_forall _ _ (fun i => path_forall _ _ (fun a => path_forall _ _ (p i a)))
      @ path_forall _ _ (fun i => path_forall _ _ (fun a => path_forall _ _ (q i a)))
    = path_forall _ _ (fun i => path_forall _ _ (fun a => path_forall _ _
        (fun b => p i a b @ q i a b))).
Proof.
  refine ((path_forall_pp _ _ _ _ _)^ @ _).
  apply ap. apply path_forall. intro i.
  refine ((path_forall_pp _ _ _ _ _)^ @ _).
  apply ap. apply path_forall. intro a.
  apply inverse. apply path_forall_pp.
Defined.

Definition ap_const_composition {A B Z : Type} (f : A -> B)
  {a b : A} (p : a = b) (z : Z)
  : (ap_const p z)^ @ ap_compose f (fun _ => z) p
    = (ap_const (ap f p) z)^.
Proof. destruct p. reflexivity. Defined.

